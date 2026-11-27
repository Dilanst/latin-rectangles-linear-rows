import Erdos725Articulo1.ProyeccionTorre
import Erdos725Articulo1.InversaHessiano

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

noncomputable def greenEnCasilla {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  let g := (hessianoAjustado D)⁻¹
  g (.inl i) (.inl i)+g (.inl i) (.inr j)+g (.inr j) (.inl i)+g (.inr j) (.inr j)

theorem green_casilla_descentrado {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) (i j : Fin n) :
    let b := D-U n
    greenEnCasilla D i j-2 = aditivoTorre (-(CoefResidual.K b).diag) i j-2*(b*CoefResidual.G b) i j-1/n := by
  dsimp only
  rw [greenEnCasilla,formula_inversa_hessiano hn hD hg]
  simp [aditivoTorre,CoefResidual.K,mediaLineas,-Matrix.transpose_mul,-Matrix.transpose_sub]
  ring

noncomputable def deltaIncidencia {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :=
  let s := aditivoTorre (potencialLinealTorre D)
  1/12+n*(sumaCeldas (fun i j => 4/3*D i j^3-D i j*s i j^2/2 +
    (D i j*s i j+2*D i j^2)*(greenEnCasilla D i j-2)/2) - (∑ a, (masaCuadradaLinea D a)^2)/4)

noncomputable def deltaProyeccion {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :=
  let s := aditivoTorre (potencialLinealTorre D)
  let b := D-U n
  let π := aditivoTorre (-(CoefResidual.K b).diag)
  let W := b*CoefResidual.G b
  1/12+n*(sumaCeldas (fun i j => 5/6*D i j^3 + D i j*(D i j+s i j)^2/2 -
    W i j*D i j*(D i j+s i j) - D i j^2/(2*n) + D i j^2*π i j/2 - D i j^2*W i j) -
    (∑ a, (masaCuadradaLinea D a)^2)/4)

/-- Igualdad con el Green y el potencial físicos en la clase de las matrices biestocásticas.
    Fuente: ap_identidad.tex:11–23. -/
theorem delta_igual_en_la_clase {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) :
    deltaProyeccion D = deltaIncidencia D := by
  simp only [deltaProyeccion,deltaIncidencia,green_casilla_descentrado hn D hD hg]
  rw [igualdad_coeficientes_torre D _ _ _ (ecuacion_potencial_lineal_torre hn D hD hg)]

end Erdos725.Articulo1
