#!/usr/bin/env python3
"""Control reproducible de las fuentes propias, firmas y pruebas."""
import hashlib
import json
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
with (ROOT / "firmas.json").open(encoding="utf-8") as stream:
    fixed = json.load(stream)

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def run(*cmd, capture=False):
    return subprocess.run(cmd, cwd=ROOT, check=True, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE if capture else None).stdout

def owned_sources():
    paths = []
    for folder, dirs, files in os.walk(ROOT):
        dirs[:] = [name for name in dirs if name not in {".lake", ".git"}]
        paths.extend(Path(folder) / name for name in files if name.endswith(".lean"))
    return sorted(paths)

def check_sources():
    files = owned_sources()
    banned = re.compile(r"\b(admit|axiom|native_decide|implemented_by|sorryAx|unsafeCast)\b")
    forbidden_options = re.compile(r"set_option\s+(?:debug\.skipKernelTC|debug\.skipKernelTypeCheck|"
                                   r"warningAsError\s+false)")
    marks = []
    for path in files:
        source = path.read_text(encoding="utf-8")
        require(not banned.search(source) and not forbidden_options.search(source), path.as_posix())
        for row, line in enumerate(source.splitlines(), 1):
            if re.search(r"\bsorry\b", line):
                require(path == ROOT / "Objetivos.lean", f"{path}:{row}")
                marks.append(row)
        for target in ("Objetivos", "Auditoria", "Comprobaciones"):
            require(not re.search(r"^\s*(?:public\s+)?import\s+.*\b" + target + r"\b", source, re.M),
                    f"Dependencia de {target} en {path}")
    require(len(marks) == fixed["pendientes"], "Número inesperado de objetivos pendientes")
    core = ROOT / "Erdos725Articulo1/Enunciados.lean"
    require(digest(core.read_bytes()) == fixed["enunciados"], "Huella de los enunciados")
    goals = (ROOT / "Objetivos.lean").read_bytes()
    require(digest(goals)==fixed["objetivos"], "Huella de los objetivos")
    for name, h in fixed["firmas"].items():
        match = re.search(rb"(?m)^theorem " + name.encode() + rb"\b[\s\S]*? := by", goals)
        require(match and digest(match[0]) == h, name)
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.27.0", "Lean")
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    require(any(p["name"] == "mathlib" and p["rev"] == "a3a10db0e9d66acbebf76c5e6a135066525ac900"
                for p in packages), "Mathlib")
    return files

def check_axioms(output, names):
    found = dict()
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for name, field in re.findall(pattern, output):
        axioms = tuple(a.strip() for a in field.split(",") if a.strip())
        require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, f"{name}: {axioms}")
        found[name] = axioms
    require(set(found) == set(names), "Lista incompleta de consultas al núcleo")

if __name__ == "__main__":
    files = check_sources()
    run("lake", "build")
    run("lake", "build", "Objetivos")
    strict=[f for f in files if f.name!="Auditoria.lean" and (f.name!="Objetivos.lean" or not fixed["pendientes"])]
    def check_file(f):
        run("lake", "env", "lean", "-DwarningAsError=true", f.relative_to(ROOT).as_posix())
    with ThreadPoolExecutor(max_workers=3) as workers:
        list(workers.map(check_file,strict))
    output = run("lake", "env", "lean", "-DwarningAsError=true", "Auditoria.lean", capture=True)
    names = re.findall(r"(?m)^#print axioms (\S+)$", (ROOT/"Auditoria.lean").read_text())
    small = ["Erdos725.Articulo1." + name for name in re.findall(r"(?m)^theorem (\w+) ",
             (ROOT/"Comprobaciones.lean").read_text(encoding="utf-8"))]
    block = "import Comprobaciones\n" + "".join("#print axioms "+name+"\n" for name in small)
    output += subprocess.run(["lake","env","lean","-DwarningAsError=true","--stdin"], input=block,
                             cwd=ROOT, text=True, encoding="utf-8", stdout=subprocess.PIPE, check=True).stdout
    names += small
    done=["Erdos725.Articulo1."+n for n in fixed["resueltos"]]
    if done:
        block="import Objetivos\n"+"".join("#print axioms "+name+"\n" for name in done)
        output+=subprocess.run(["lake","env","lean","-DwarningAsError=true","--stdin"],input=block,
                              cwd=ROOT,text=True,encoding="utf-8",stdout=subprocess.PIPE,check=True).stdout
        names+=done
    check_axioms(output, names)
    print(output, end="")
    print(f"Control completo: {len(names)} consultas y {fixed['pendientes']} objetivos pendientes.")
