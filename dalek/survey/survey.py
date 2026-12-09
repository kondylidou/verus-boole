#!/usr/bin/env python3
"""Survey: push every dalek-lite exec function through the pipeline and record where it stops.

    survey.py list                 json/*.json -> functions.json
    survey.py translate [-j N]     Verus JSON -> Boole, one function at a time
    survey.py check [-j N]         Boole -> Strata-Boole parse + type check
    survey.py cvc5 [-j N]          Boole -> cvc5 on every obligation (a diagnosis, not a result)
    survey.py hoare [-j N]         Boole -> Lean proof of the contract triple (smt finisher)
    survey.py report               funnel table and failure reasons -> report.md

Every stage reads and writes results.json, and can be run again; `--redo` forgets a stage's
results, `--only <substring>` restricts a stage to matching functions.

Inputs: json/ holds the whole-crate export
(`cargo verus verify -p curve25519-dalek -- --export-lean-all`, run in dalek-lite).
"""
import argparse, collections, concurrent.futures as cf, json, os, random, re, shutil, signal, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
JSON_DIR = os.path.join(HERE, "json")              # the Verus export
OUT = os.path.join(HERE, "out")
FUNCS = os.path.join(HERE, "functions.json")
RESULTS = os.path.join(HERE, "results.json")
VERUS_LEAN = os.path.join(HERE, "..", "..", ".lake", "build", "bin", "verus-lean")
STRATA_BOOLE = os.environ.get("STRATA_BOOLE", os.path.expanduser("~/Developer/Strata-Boole"))
CRATE = "curve25519_dalek"
FLAGS = ["--drop-proof-hints", "--values-invariants", "--literal-consts-as-axioms",
         "--index-by-prefix", "--total-select", "--short-names"]


def load(path, default):
    return json.load(open(path)) if os.path.exists(path) else default


def save(path, obj):
    tmp = path + ".tmp"
    json.dump(obj, open(tmp, "w"), indent=1, sort_keys=True)
    os.replace(tmp, path)


def run(cmd, timeout, cwd=None, env=None):
    """(exit code or 'timeout', stdout, stderr, seconds).  On a timeout the whole process
    group goes: `lake env lean` has `lean` and the solver under it."""
    t = time.time()
    p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
        return p.returncode, out, err, time.time() - t
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = p.communicate()
        return "timeout", out or "", err or "", time.time() - t


# ---------------------------------------------------------------- list

def norm_path(path):
    """A path with a plain crate name and plain segment names.  Newer Verus writes the crate as
    `"Vstd"` or `{"Id": [name, hash]}` and a segment as `{"T": [name, n]}`, `{"V": [name, n]}`
    or `{"Impl": n}`."""
    k = path.get("krate")
    if isinstance(k, dict):
        k = k["Id"][0]
    elif k in ("Internal", None):
        k = "anonymous"
    else:
        k = k.lower() if k in ("Core", "Alloc", "Vstd") else k
    segs = []
    for seg in path["segments"]:
        if isinstance(seg, dict):
            (kind, v), = seg.items()
            seg = v[0] if kind in ("T", "V") else f"{kind.lower()}&%{v}"
        segs.append(seg)
    return {"krate": k, "segments": segs}


def module_of(decl):
    return ".".join(norm_path(decl["owning_module"])["segments"]) if decl.get("owning_module") else ""


def ident_key(path):
    path = norm_path(path)
    return ".".join([path["krate"]] + path["segments"]).lower()


def typ_has_mut(t):
    return '"Mutable"' in json.dumps(t) or '"Mut"' in json.dumps(t)


def scan(json_dir, jobs):
    """The exec functions of the crate in `json_dir`, with the translator's names for them."""
    files = sorted(f for f in os.listdir(json_dir) if f.endswith(".json"))
    funcs = {}        # ident key -> record
    shard_modules = {}  # json file -> modules that own a declaration in it
    file_traits = {}    # json file -> traits whose methods it declares
    trait_impls = collections.defaultdict(set)  # trait -> modules of the crate that implement it
    for f in files:
        d = json.load(open(os.path.join(json_dir, f)))
        mods, traits = set(), set()
        for decl in d["decls"]:
            x = decl.get("x")
            if not isinstance(x, dict) or "name" not in x or "path" not in x["name"]:
                continue
            p = norm_path(x["name"]["path"])
            kind = x.get("kind") if isinstance(x.get("kind"), dict) else {}
            if "TraitMethodDecl" in kind:
                traits.add(ident_key(p).rsplit(".", 1)[0])
            if p["krate"] != CRATE:
                continue
            if "TraitMethodImpl" in kind:
                trait_impls[ident_key(kind["TraitMethodImpl"]["trait_path"])].add(module_of(x))
            if decl["DeclType"] in ("SpecFn", "ProofFn", "ExecFn"):
                mods.add(module_of(x))
            if decl["DeclType"] not in ("ExecFn", "ProofFn"):
                continue
            key = ident_key(p)
            has = x["has"]
            body = x.get("exec_proof_check") is not None
            rec = funcs.setdefault(key, {
                "kind": "exec" if decl["DeclType"] == "ExecFn" else "proof",
                "ident": key, "module": module_of(x), "name": p["segments"][-1],
                "segments": p["segments"], "has_requires": has["has_requires"],
                "has_ensures": has["has_ensures"], "has_body": False, "json": None,
            })
            if body and not rec["has_body"]:
                rec["has_body"] = True
                rec["json"] = f
                blob = json.dumps(x["exec_proof_check"]["body"])
                rec["loops"] = blob.count('"Loop"')
                rec["calls"] = blob.count('"Call"')
                rec["size"] = len(blob)
        shard_modules[f] = sorted(mods)
        file_traits[f] = sorted(traits)
    # module -> the json files that verify it: those holding the bodies of its functions (a
    # function with `spinoff_prover` has a file of its own), and the file named after it
    mod_file = collections.defaultdict(set)
    for r in funcs.values():
        if r["json"]:
            mod_file[r["module"]].add(r["json"])
    for f in files:
        stem = f[len(CRATE) + 1:-len(".json")]
        for m in shard_modules[f]:
            if m.replace(".", "_") == stem:
                mod_file[m].add(f)
    mod_file = {m: sorted(fs) for m, fs in mod_file.items()}
    # the long Boole names, from the translator itself
    def names_of(f):
        tmp = os.path.join(OUT, "_names", f[:-5])
        shutil.rmtree(tmp, ignore_errors=True); os.makedirs(tmp)
        os.symlink(os.path.join(json_dir, f), os.path.join(tmp, f))
        env = dict(os.environ, VERUS_LEAN_DEBUG_STMS="1")
        _, _, err, _ = run([VERUS_LEAN, "boole", tmp, os.devnull], 300, env=env)
        return re.findall(r"^\[names\] (?:execFn|proofFn) ident=(\S+) long=(\S+)$", err, re.M)
    names = {}
    with cf.ThreadPoolExecutor(jobs) as ex:
        for pairs in ex.map(names_of, files):
            for ident, long in pairs:
                names[ident.lower()] = long
    for r in funcs.values():
        r["long"] = names.get(r["ident"])
    trait_impls = {t: sorted(ms) for t, ms in trait_impls.items()}
    return files, funcs, shard_modules, mod_file, file_traits, trait_impls


def collisions(funcs):
    """Idents of exec functions whose Boole name another exec function also has."""
    by_long = collections.defaultdict(list)
    for r in funcs.values():
        if r["long"] and r["kind"] == "exec":
            by_long[r["long"]].append(r)
    return {r["ident"]: r for rs in by_long.values() if len(rs) > 1 for r in rs}


def cmd_list(args):
    files, funcs, shard_modules, mod_file, file_traits, trait_impls = scan(JSON_DIR, args.jobs)
    left = collisions(funcs)
    for r in funcs.values():
        r["ambiguous"] = r["ident"] in left
        r["contract"] = r["has_requires"] or r["has_ensures"]
        r["id"] = re.sub(r"[^A-Za-z0-9]+", "_", r["ident"][len(CRATE) + 1:]).strip("_")
    save(FUNCS, {"functions": sorted(funcs.values(), key=lambda r: r["ident"]),
                 "module_file": mod_file, "shard_modules": shard_modules,
                 "file_traits": file_traits, "trait_impls": trait_impls})
    pf = [r for r in funcs.values() if r["kind"] == "proof"]
    print(f"proof functions: {len(pf)}; with a body: {sum(r['has_body'] for r in pf)}; "
          f"no long name: {sum(r['has_body'] and not r['long'] for r in pf)}")
    fs = [r for r in funcs.values() if r["kind"] == "exec"]
    print(f"{len(files)} json files, {len(fs)} exec functions of the crate")
    print(f"  with a contract: {sum(r['contract'] for r in fs)}")
    print(f"  with a contract and a body: {sum(r['contract'] and r['has_body'] for r in fs)}")
    print(f"  with a contract, no body (external_body / trait declaration): {sum(r['contract'] and not r['has_body'] for r in fs)}")
    print(f"  with a body, no long name found: {[r['ident'] for r in fs if r['has_body'] and not r['long']]}")
    print(f"  sharing a Boole name: {sum(r['ambiguous'] for r in fs)}")


def targets(args):
    meta = load(FUNCS, None) or sys.exit("run `survey.py list` first")
    fs = [r for r in meta["functions"] if r["contract"] and r["has_body"] and r.get("kind", "exec") == args.kind]
    if args.only:
        fs = [r for r in fs if args.only in r["ident"]]
    if args.sample:
        fs = random.Random(0).sample(fs, min(args.sample, len(fs)))
    return meta, fs


def pool(args, fs, work, stage):
    res = load(RESULTS, {})
    if args.redo:
        for r in fs:
            res.get(r["id"], {}).pop(stage, None)
    todo = [r for r in fs if stage not in res.get(r["id"], {})]
    print(f"{stage}: {len(todo)} to do, {len(fs) - len(todo)} done already")
    done = 0
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(work, r): r for r in todo}
        for fut in cf.as_completed(futs):
            r = futs[fut]
            try:
                out = fut.result()
            except Exception as e:  # a bug of the driver, not a result
                out = {"status": "driver-error", "reason": repr(e)[:300]}
            if out is None:
                continue
            res.setdefault(r["id"], {})[stage] = out
            done += 1
            if done % 10 == 0 or done == len(todo):
                save(RESULTS, res)
                print(f"  {done}/{len(todo)}", flush=True)
    save(RESULTS, res)
    c = collections.Counter(res[r["id"]][stage]["status"] for r in fs if stage in res.get(r["id"], {}))
    print(stage, dict(c))


# ---------------------------------------------------------------- translate

PROC_RE = re.compile(r"^procedure\s+([A-Za-z0-9_'.$]+)", re.M)
TOP_RE = re.compile(r"^(procedure|function|rec function|axiom|type|datatype|const|var|mutual) ")


def procedures(st):
    """[(name, has_body)] of a Boole program: a body is a `{` line after the `spec` block."""
    out, cur, body = [], None, False
    for line in st.split("\n"):
        m = re.match(r"^procedure\s+([A-Za-z0-9_'.$]+)", line)
        if m:
            if cur: out.append((cur, body))
            cur, body = m.group(1), False
        elif cur and TOP_RE.match(line):
            out.append((cur, body)); cur = None
        elif cur and line == "{":
            body = True
    if cur: out.append((cur, body))
    return out


def shards_for(meta, r):
    """The function's own module, every module that owns a declaration it can see, and
    every module that implements a trait one of these declares a method of."""
    files = {r["json"]}
    for m in meta["shard_modules"][r["json"]]:
        files.update(meta["module_file"].get(m, []))
    todo = list(files)
    while todo:
        for t in meta["file_traits"][todo.pop()]:
            for m in meta["trait_impls"].get(t, []):
                for f in meta["module_file"].get(m, []):
                    if f not in files:
                        files.add(f); todo.append(f)
    return sorted(files)


def first_error(text):
    for line in text.split("\n"):
        s = line.strip()
        if s and not s.startswith("warning") and not s.startswith("["):
            return s[:300]
    return ""


def translate_one(meta, r):
    d = os.path.join(OUT, r["id"])
    sh = os.path.join(d, "shards")
    shutil.rmtree(sh, ignore_errors=True); os.makedirs(sh)
    for f in shards_for(meta, r):
        os.symlink(os.path.join(JSON_DIR, f), os.path.join(sh, f))
    if not r["long"]:
        return {"status": "error", "reason": "the translator drops the declaration when it reads the export"}
    st = os.path.join(d, "prog.boole.st")
    if os.path.exists(st): os.remove(st)
    code, out, err, secs = run([VERUS_LEAN, "boole", "--only", r["long"]] + FLAGS + [sh, st], 300)
    open(os.path.join(d, "translate.log"), "w").write(err + out)
    res = {"seconds": round(secs, 1)}
    if code == "timeout":
        return dict(res, status="timeout")
    if code != 0 or not os.path.exists(st):
        return dict(res, status="error", reason=first_error(err) or first_error(out) or f"exit {code}")
    text = open(st).read()
    procs = procedures(text)
    with_body = [n for n, b in procs if b]
    res.update(lines=text.count("\n"), procedures=len(procs), bodies=with_body,
               axioms=len(re.findall(r"^axiom ", text, re.M)),
               trusted=[n for n, b in procs if not b],
               warnings=len(re.findall(r"^warning", err, re.M)))
    if not with_body:
        return dict(res, status="no-body", reason="the entry procedure has no body")
    return dict(res, status="ok")


def cmd_translate(args):
    meta, fs = targets(args)
    pool(args, fs, lambda r: translate_one(meta, r), "translate")


# ---------------------------------------------------------------- cvc5

LEAN_HEAD = """import StrataBoole.MetaVerifier
{imports}
open Strata

set_option maxRecDepth 100000

def surveyPgm : StrataDDM.Program :=
#strata
{st}
#end
"""

CVC5_TAIL = """
#eval Strata.Boole.verify "cvc5" surveyPgm
  (options := {{ Core.VerifyOptions.quiet with solverTimeout := {limit}, vcgen := .symbolic }})
"""


def lean_run(path, timeout):
    # what `lake build` passes: the stack size of the lakefile, and the cvc5 bindings the
    # `smt` tactic calls into
    plug = os.path.join(STRATA_BOOLE, ".lake", "packages", "cvc5", ".lake", "build", "lib", "libcvc5_cvc5.dylib")
    return run(["lake", "env", "lean", "--tstack=32768", f"--plugin={plug}", path], timeout, cwd=STRATA_BOOLE)


def lean_errors(out):
    """[(line, message)] of the `error:` diagnostics of a `lean` run."""
    errs = []
    for m in re.finditer(r"^[^\n:]+:(\d+):\d+: error: (.*(?:\n(?!\S+:\d+:\d+: ).*)*)", out, re.M):
        errs.append((int(m.group(1)), m.group(2).strip()))
    return errs


def cvc5_one(args, r, tr):
    if tr.get("status") != "ok":
        return None
    d = os.path.join(OUT, r["id"])
    st = open(os.path.join(d, "prog.boole.st")).read().rstrip("\n")
    lean = os.path.join(d, "cvc5.lean")
    head = LEAN_HEAD.format(imports="", st=st)
    open(lean, "w").write(head + CVC5_TAIL.format(limit=args.solver_limit))
    code, out, err, secs = lean_run(lean, args.timeout)
    open(os.path.join(d, "cvc5.log"), "w").write(out + err)
    res = {"seconds": round(secs, 1)}
    if code == "timeout":
        return dict(res, status="timeout")
    n_prog = head.count("\n")
    errs = lean_errors(out + err)
    n = out.count("Obligation:")
    if n == 0:
        if errs:
            line, msg = errs[0]
            kind = "parse-error" if line <= n_prog else "type-error"
            return dict(res, status=kind, reason=msg[:400])
        return dict(res, status="ok", obligations=0, passed=0)
    ok = out.count("✅ pass")
    res.update(obligations=n, passed=ok, failed=out.count("❌"), unknown=out.count("❓"),
               errors=out.count("🚨"))
    return dict(res, status="ok" if ok == n else "not-all-pass")


CHECK_TAIL = """
#eval match Strata.Boole.typeCheck surveyPgm with
  | .ok _ => IO.println "TYPECHECK OK"
  | .error e => throw (IO.userError (toString (e.format none)))
"""


def check_one(args, r, tr):
    """Parse and type check only: no solver."""
    if tr.get("status") != "ok":
        return None
    d = os.path.join(OUT, r["id"])
    st = open(os.path.join(d, "prog.boole.st")).read().rstrip("\n")
    lean = os.path.join(d, "check.lean")
    head = LEAN_HEAD.format(imports="", st=st)
    open(lean, "w").write(head + CHECK_TAIL)
    code, out, err, secs = lean_run(lean, args.timeout)
    open(os.path.join(d, "check.log"), "w").write(out + err)
    res = {"seconds": round(secs, 1)}
    if code == "timeout":
        return dict(res, status="timeout")
    if "TYPECHECK OK" in out:
        return dict(res, status="ok")
    errs = lean_errors(out + err)
    if not errs:
        return dict(res, status="type-error", reason=(out + err)[-300:])
    line, msg = errs[0]
    return dict(res, status="parse-error" if line <= head.count("\n") else "type-error", reason=msg[:400])


def cmd_check(args):
    meta, fs = targets(args)
    res = load(RESULTS, {})
    pool(args, fs, lambda r: check_one(args, r, res.get(r["id"], {}).get("translate", {})), "check")


def cmd_cvc5(args):
    meta, fs = targets(args)
    res = load(RESULTS, {})
    pool(args, fs, lambda r: cvc5_one(args, r, res.get(r["id"], {}).get("translate", {})), "cvc5")


# ---------------------------------------------------------------- hoare

HOARE_TAIL = """
namespace Survey

boole_reflect surveyPgm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple surveyPgm_ast params "{proc}" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

#print axioms contract

end Survey
"""
HOARE_STEPS = ["hoare_contract", "hoare_vcs", "hoare_lift", "smt"]


def hoare_one(args, r, prev):
    checked = prev["check"]["status"] == "ok" if "check" in prev else \
        prev.get("cvc5", {}).get("status") in ("ok", "not-all-pass", "timeout")
    if not checked:
        return None
    d = os.path.join(OUT, r["id"])
    st = open(os.path.join(d, "prog.boole.st")).read().rstrip("\n")
    proc = prev["translate"]["bodies"][0]
    head = LEAN_HEAD.format(imports="import StrataBoole.HoareLogic.Pipeline\nimport Smt\nimport Smt.Real", st=st)
    lean = os.path.join(d, "hoare.lean")
    text = head + HOARE_TAIL.format(proc=proc)
    open(lean, "w").write(text)
    code, out, err, secs = lean_run(lean, args.timeout)
    open(os.path.join(d, "hoare.log"), "w").write(out + err)
    res = {"seconds": round(secs, 1), "procedure": proc}
    if code == "timeout":
        return dict(res, status="timeout")
    lines = text.split("\n")
    errs = lean_errors(out + err)
    if not errs:
        m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
        ax = [a.strip() for a in m.group(1).split(",")] if m else None
        if ax is not None and not any("sorry" in a for a in ax):
            return dict(res, status="proved", axioms=ax)
        return dict(res, status="error", step="?", reason=(out + err)[-300:])
    line, msg = errs[0]
    src = lines[line - 1].strip() if 0 < line <= len(lines) else ""
    step = next((s for s in HOARE_STEPS if s in src),
                "boole_reflect" if "boole_reflect" in src else "whole proof" if src.startswith("theorem") else "program")
    return dict(res, status="error", step=step, reason=msg[:400])


def cmd_hoare(args):
    meta, fs = targets(args)
    res = load(RESULTS, {})
    pool(args, fs, lambda r: hoare_one(args, r, res.get(r["id"], {})), "hoare")


# ---------------------------------------------------------------- report

OBL_RE = re.compile(r"^Obligation: (\S+)\n(?:Property: .*\n)?Result: (.*)$", re.M)
LIB_RE = re.compile(r"^(pos|nat)\.")


def bucket(reason):
    """A failure reason with the names and numbers taken out, so that like groups with like."""
    lines = reason.split("\n")
    if "Ill-formed call" in reason:
        return "Ill-formed call: the result variables do not match the output parameters of the callee"
    if lines[0].startswith("could not synthesize default value for parameter"):
        return "the procedure has type parameters"
    if lines[0].startswith("❌ Type checking error") and len(lines) > 1:
        # the cause is after `Procedure 'p': [the statement]: `
        lines = [re.sub(r"^Procedure '[^']*': \[.*?\]: ", "", " ".join(l.strip() for l in lines[1:]))]
        lines[0] = re.sub(r"\[[^\]]*\]", "[_]", lines[0])
        lines[0] = re.sub(r"\(\[_\]\) → \(\[_\]\)|\([A-Za-z_]+\)", "_", lines[0])
        lines[0] = re.sub(r"\b(to|but) [A-Za-z0-9_]+ ", r"\1 _ ", lines[0])
    s = re.sub(r"`[^`]*`|'[^']*'|\"[^\"]*\"", "_", lines[0])
    s = re.sub(r"\b[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z0-9_&%]+)+\b", "_", s)
    s = re.sub(r"\d+", "N", s)
    return s[:110]


def cmd_report(args):
    meta = load(FUNCS, None) or sys.exit("run `survey.py list` first")
    res = load(RESULTS, {})
    allf = [r for r in meta["functions"] if r.get("kind", "exec") == args.kind]
    fs = [r for r in allf if r["contract"] and r["has_body"]]
    get = lambda r, s: res.get(r["id"], {}).get(s, {})
    L = []
    L.append("# dalek-lite survey\n")
    L.append(f"Exec functions of the crate: {len(allf)}; with a contract: {sum(r['contract'] for r in allf)}; "
             f"with a contract and a body Verus checks: {len(fs)}.\n")
    tr_ok = [r for r in fs if get(r, "translate").get("status") == "ok"]
    ran = [r for r in fs if get(r, "cvc5")]
    typed = [r for r in fs if get(r, "check").get("status") == "ok"]
    cv_ok = [r for r in ran if get(r, "cvc5")["status"] == "ok"]
    ho_ok = [r for r in fs if get(r, "hoare").get("status") == "proved"]
    L.append("| stage | functions |\n|---|---|")
    L.append(f"| contract and body in Verus | {len(fs)} |")
    L.append(f"| translated to Boole, entry has its body | {len(tr_ok)} |")
    L.append(f"| Boole program parses and type checks | {len(typed)} |")
    L.append(f"| Lean proves the contract triple | {len(ho_ok)} |\n")
    L.append(f"cvc5 was run on {len(ran)} of them as a diagnosis and proves every obligation of {len(cv_ok)}.\n")
    # obligations of the functions themselves: the `pos`/`nat` library ones are in every program
    tot = okc = 0
    for r in ran:
        log = os.path.join(OUT, r["id"], "cvc5.log")
        own = [(n, v) for n, v in OBL_RE.findall(open(log).read()) if not LIB_RE.match(n)] if os.path.exists(log) else []
        res[r["id"]]["cvc5"]["own"] = len(own)
        res[r["id"]]["cvc5"]["own_passed"] = sum(v.startswith("✅") for _, v in own)
        tot += len(own); okc += res[r["id"]]["cvc5"]["own_passed"]
    L.append(f"Obligations of these {len(ran)} functions (library obligations left out): "
             f"{okc} of {tot} proved by cvc5.\n")
    with open(os.path.join(HERE, "functions.csv" if args.kind == "exec" else "lemmas.csv"), "w") as f:
        f.write("function,module,loops,body_size,translate,boole_cvc5,obligations,proved,lean,lean_step,reason\n")
        for r in fs:
            t, c, h = get(r, "translate"), get(r, "cvc5"), get(r, "hoare")
            why = next((x.get("reason") for x in (h, c, t) if x.get("reason")), "")
            f.write(",".join(str(x) for x in [
                r["ident"][len(CRATE) + 1:], r["module"], r.get("loops", ""), r.get("size", ""),
                t.get("status", ""), c.get("status", ""), c.get("own", ""),
                c.get("own_passed", ""), h.get("status", ""), h.get("step", ""),
                '"' + why.split("\n")[0][:160].replace('"', "'") + '"']) + "\n")
    for stage, title in (("translate", "Translation"), ("check", "Parse and type check"),
                         ("cvc5", "cvc5"), ("hoare", "Lean")):
        c = collections.Counter(get(r, stage).get("status", "not run") for r in fs)
        L.append(f"## {title}\n")
        L.append("| outcome | functions |\n|---|---|")
        for k, v in c.most_common():
            L.append(f"| {k} | {v} |")
        L.append("")
        b = collections.defaultdict(list)
        for r in fs:
            x = get(r, stage)
            if x.get("status") in ("error", "no-body", "parse-error", "type-error", "driver-error"):
                key = (x.get("step") + ": " if x.get("step") else "") + bucket(x.get("reason", ""))
                b[(x["status"], key)].append(r["ident"][len(CRATE) + 1:])
        if b:
            L.append("| outcome | reason | functions | example |\n|---|---|---|---|")
            for (stt, key), names in sorted(b.items(), key=lambda kv: -len(kv[1])):
                L.append(f"| {stt} | {key.replace('|', '/')} | {len(names)} | {names[0]} |")
            L.append("")
    def entry_text(r):
        t = get(r, "translate")
        path = os.path.join(OUT, r["id"], "prog.boole.st")
        if t.get("status") != "ok" or not os.path.exists(path):
            return ""
        st = open(path).read()
        i = st.find("procedure " + t["bodies"][0])
        m = re.search(r"\n(procedure|function|rec function|axiom|type|datatype|const|var) ", st[i + 10:])
        return st[i:i + 10 + (m.start() if m else len(st))]
    loop = {r["id"]: bool(re.search(r"^\s*(while|for)\b", entry_text(r), re.M)) for r in fs}
    call = {r["id"]: bool(re.search(r"^\s*call\b", entry_text(r), re.M)) for r in fs}
    L.append("## Loops and calls\n")
    L.append("| entry procedure | translated | type checks | cvc5 | Lean |\n|---|---|---|---|---|")
    for title, pick in (("has a loop", lambda r: loop[r["id"]]),
                        ("no loop, has a call", lambda r: not loop[r["id"]] and call[r["id"]]),
                        ("no loop, no call", lambda r: not loop[r["id"]] and not call[r["id"]])):
        rs = [r for r in tr_ok if pick(r)]
        L.append(f"| {title} | {len(rs)} | {sum(r in typed for r in rs)} | {sum(r in cv_ok for r in rs)} | "
                 f"{sum(r in ho_ok for r in rs)} |")
    L.append("")
    L.append(f"Of the {len(ho_ok)} functions Lean proves, cvc5 proves every obligation of "
             f"{sum(r in cv_ok for r in ho_ok)}; {sum('clone' in r['name'] for r in ho_ok)} are `clone`.\n")
    L.append("## By module\n")
    L.append("| module | functions | translated | type checks | cvc5 | Lean |\n|---|---|---|---|---|---|")
    mods = collections.defaultdict(list)
    for r in fs: mods[r["module"]].append(r)
    for m, rs in sorted(mods.items(), key=lambda kv: -len(kv[1])):
        L.append(f"| {m} | {len(rs)} | {sum(r in tr_ok for r in rs)} | {sum(r in typed for r in rs)} | "
                 f"{sum(r in cv_ok for r in rs)} | {sum(r in ho_ok for r in rs)} |")
    L.append("")
    open(os.path.join(HERE, "report.md" if args.kind == "exec" else "report_lemmas.md"), "w").write("\n".join(L))
    print("\n".join(L))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", choices=["list", "translate", "check", "cvc5", "hoare", "report"])
    ap.add_argument("-j", "--jobs", type=int, default=6)
    ap.add_argument("--only", default="")
    ap.add_argument("--kind", choices=["exec", "proof"], default="exec", help="exec functions or lemmas")
    ap.add_argument("--sample", type=int, default=0, help="a fixed random sample of this many functions")
    ap.add_argument("--redo", action="store_true")
    ap.add_argument("--timeout", type=int, default=900, help="wall clock seconds per function")
    ap.add_argument("--solver-limit", type=int, default=30, help="cvc5 seconds per check")
    args = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    {"list": cmd_list, "translate": cmd_translate, "check": cmd_check, "cvc5": cmd_cvc5, "hoare": cmd_hoare,
     "report": cmd_report}[args.stage](args)


if __name__ == "__main__":
    main()
