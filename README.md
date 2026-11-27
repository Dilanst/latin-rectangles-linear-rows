# The asymptotic number of Latin rectangles with a linear number of rows

Dilan Steven Mejia

This repository contains the paper and the Lean 4 formalisation of its main results.

| Folder | Contents |
|---|---|
| `en/paper/` | The paper: LaTeX sources, which compile with XeLaTeX, the figures with the programs that generate them, and the PDF |
| `lean/` | The Lean 4 project (Lean 4.27.0, Mathlib `a3a10db0`): sources, target theorems, checking script and statement fingerprints |

## Verified results

The declarations are in the namespace `Erdos725.Articulo1`.

| Result in the paper | Declaration | File |
|---|---|---|
| Theorem 1.1 | `teoremaA_final` | `lean/Erdos725Articulo1/ResultadosFinales.lean` |
| Theorem 1.2 | `teoremaS_final` | `lean/Erdos725Articulo1/Lestrella.lean` |
| Corollary 1.3 | `corolarioHM_final` | `lean/Erdos725Articulo1/ResultadosFinales.lean` |
| Lemma 6.1, proof by the static estimate | `casillas` | `lean/Erdos725Articulo1/ResultadosFinales.lean` |
| Lemma 6.1, proof by insertion | `casillas_por_insercion` | `lean/Erdos725Articulo1/CasillasPorInsercion.lean` |
| Static estimate (L*) | `lestrella` | `lean/Erdos725Articulo1/Lestrella.lean` |
| Brégman's inequality | `bregman` | `lean/Erdos725Articulo1/Bregman.lean` |

The statements are in `lean/Erdos725Articulo1/Enunciados.lean`. For all these declarations,
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Checking

With [elan](https://github.com/leanprover/elan) installed, run from `lean/`:

```sh
lake exe cache get
python3 comprobar.py
```

`comprobar.py` compiles every source with warnings treated as errors, compares the statements and the
four target theorems with the fingerprints in `firmas.json`, and queries the axioms of the 847 public
declarations. It ends with the line `Control completo: 847 consultas y 0 objetivos pendientes.`
(complete check: 847 queries and no pending targets).

To repeat the kernel check, build the tag `v4.27.0` of
[lean4checker](https://github.com/leanprover/lean4checker) and run, from `lean/`,
`lake env <path>/lean4checker <module>` for each module. A clean rebuild with the official Mathlib
cache reproduced all 847 axiom reports, and lean4checker accepted the 269 modules of the project.
