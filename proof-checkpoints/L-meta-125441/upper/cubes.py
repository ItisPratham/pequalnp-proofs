"""Run canonical NOT-position cubes of decide.py in parallel.
usage: cubes.py S n seconds [workers] [extra decide args...]; appends JSON lines to cubes.jsonl"""
import itertools, json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
HERE = Path(__file__).resolve().parent
def cubes(S, n):
    out = []
    for k in range(n + 1):
        for Q in itertools.combinations(range(k + 1, S), n - k):
            P = set(range(k)) | set(Q)
            if all(t - 1 not in P for t in Q):
                out.append(sorted(P))
    return out
def done_cubes(S, extra):
    d = {}
    f = HERE / "cubes.jsonl"
    if f.exists():
        for line in f.read_text().splitlines():
            r = json.loads(line)
            if r["size"] == S and r.get("tag") == " ".join(extra) and r["result"] != "TIMEOUT":
                d[tuple(r["nots"])] = r["result"]
    return d
if __name__ == "__main__":
    S, n, secs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    extra = sys.argv[5:]
    skip = done_cubes(S, extra)
    todo = [c for c in cubes(S, n) if tuple(c) not in skip]
    print(f"S={S} n={n}: {len(cubes(S, n))} cubes, {len(todo)} to run", flush=True)
    def run(c):
        p = subprocess.run([sys.executable, "-I", str(HERE / "decide.py"), str(S), "--nots", *map(str, c),
                            "--seconds", secs, "--canon", *extra], capture_output=True, text=True)
        line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else json.dumps({"size": S, "nots": c, "result": "ERROR", "err": p.stderr[-300:]})
        r = json.loads(line); r["tag"] = " ".join(extra)
        with open(HERE / "cubes.jsonl", "a") as f:
            f.write(json.dumps(r) + "\n")
        print(json.dumps(r), flush=True)
        if r["result"] == "SAT":
            print("FOUND", r, flush=True)
        return r
    with ThreadPoolExecutor(workers) as ex:
        list(ex.map(run, todo))
