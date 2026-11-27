# The asymptotic number of Latin rectangles with a linear number of rows

Dilan Steven Mejia

Este repositorio reúne el artículo y la formalización en Lean 4 de sus resultados principales.

| Carpeta | Contenido |
|---|---|
| `en/paper/` | El artículo, en inglés: fuentes LaTeX, que se compilan con XeLaTeX, las figuras con sus programas y el PDF |
| `lean/` | El proyecto Lean 4 (Lean 4.27.0, Mathlib `a3a10db0`): fuentes, objetivos, comprobación y huellas de los enunciados |

## Resultados verificados

Las declaraciones están en el espacio de nombres `Erdos725.Articulo1`.

| Resultado del artículo | Declaración | Archivo |
|---|---|---|
| Teorema 1.1 | `teoremaA_final` | `lean/Erdos725Articulo1/ResultadosFinales.lean` |
| Teorema 1.2 | `teoremaS_final` | `lean/Erdos725Articulo1/Lestrella.lean` |
| Corolario 1.3 | `corolarioHM_final` | `lean/Erdos725Articulo1/ResultadosFinales.lean` |
| Lema 6.1, prueba por la estimación estática | `casillas` | `lean/Erdos725Articulo1/ResultadosFinales.lean` |
| Lema 6.1, prueba por inserción | `casillas_por_insercion` | `lean/Erdos725Articulo1/CasillasPorInsercion.lean` |
| Estimación estática (L*) | `lestrella` | `lean/Erdos725Articulo1/Lestrella.lean` |
| Desigualdad de Brégman | `bregman` | `lean/Erdos725Articulo1/Bregman.lean` |

Los enunciados están en `lean/Erdos725Articulo1/Enunciados.lean`. Para todas estas declaraciones,
`#print axioms` solo devuelve `propext`, `Classical.choice` y `Quot.sound`.

## Comprobación

Con [elan](https://github.com/leanprover/elan) instalado, desde `lean/`:

```sh
lake exe cache get
python3 comprobar.py
```

`comprobar.py` compila cada fuente con los avisos tratados como errores, compara los enunciados y los
cuatro objetivos con las huellas de `firmas.json` y consulta los axiomas de las 847 declaraciones
públicas. Termina con la línea `Control completo: 847 consultas y 0 objetivos pendientes.`

Para repetir la comprobación del núcleo, se compila la etiqueta `v4.27.0` de
[lean4checker](https://github.com/leanprover/lean4checker) y se ejecuta, desde `lean/`,
`lake env <ruta>/lean4checker <módulo>` para cada módulo. Una recompilación limpia con la caché oficial
de Mathlib reprodujo las 847 salidas de axiomas, y lean4checker aceptó los 269 módulos del proyecto.
