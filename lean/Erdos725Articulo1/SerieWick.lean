import Erdos725Articulo1.WickExcesoUno
import Erdos725Articulo1.SustitucionWick

open Finset Matrix

namespace Erdos725.Articulo1.Diagramas

theorem wick_homogeneo {ι R : Type*} [CommRing R] (C : ι → ι → R) (z : R) (p : ℕ)
    (l : List ι) : wick (fun a b => z * C a b) p l = z^p * wick C p l := by
  induction p generalizing l with
  | zero => cases l <;> simp [wick]
  | succ p ih =>
    cases l with
    | nil => simp [wick]
    | cons a l =>
      simp only [wick,ih]
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro y _
      rw [pow_succ]
      ring

/-- Parte con exactamente p pares. La lista l enumera los factores del producto.
Los grados recorren 0,…,2p y se filtran por su suma antes de evaluar el momento. -/
noncomputable def terminosPares {ι : Type*} [Fintype ι] (l : List ι)
    (C : ι → ι → PowerSeries ℝ) (p : ℕ) : PowerSeries ℝ := by
  classical
  exact ∑ g : ι → Fin (2*p+1),
    let ocurrencias := l.flatMap (fun a => List.replicate (g a).val a)
    if ocurrencias.length = 2*p then
      algebraMap ℚ (PowerSeries ℝ) ((l.map (fun a => phi (g a).val)).prod) * wick C p ocurrencias
    else 0

theorem terminos_homogeneos {ι : Type*} [Fintype ι] (l : List ι)
    (C : ι → ι → PowerSeries ℝ) (z : PowerSeries ℝ) (p : ℕ) :
    terminosPares l (fun a b => z * C a b) p = z^p * terminosPares l C p := by
  classical
  unfold terminosPares
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  dsimp only
  split_ifs
  · rw [wick_homogeneo]
    ring
  · rw [mul_zero]

/-- En grado n sólo intervienen las contracciones con a lo sumo n pares, pues cada
entrada de la covarianza tiene término constante nulo. -/
theorem coef_nulo_de_pares {ι : Type*} [Fintype ι] (l : List ι)
    (D : ι → ι → PowerSeries ℝ) {n p : ℕ} (h : n < p) :
    PowerSeries.coeff n (terminosPares l (fun a b => PowerSeries.X * D a b) p) = 0 := by
  rw [terminos_homogeneos,PowerSeries.coeff_X_pow_mul',if_neg h.not_ge]

/-- Serie de todos los diagramas para covarianza XD. El coeficiente n es una suma finita. -/
noncomputable def serieDiagramas {ι : Type*} [Fintype ι] (l : List ι)
    (D : ι → ι → PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => ∑ p ∈ range (n+1),
    PowerSeries.coeff n (terminosPares l (fun a b => PowerSeries.X * D a b) p))

/-- Todo truncamiento mayor o igual que n reproduce exactamente el coeficiente de orden n. -/
theorem coef_serieDiagramas {ι : Type*} [Fintype ι] (l : List ι)
    (D : ι → ι → PowerSeries ℝ) {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (serieDiagramas l D) = PowerSeries.coeff n
      (∑ p ∈ range (N+1), terminosPares l (fun a b => PowerSeries.X * D a b) p) := by
  rw [serieDiagramas,PowerSeries.coeff_mk,map_sum]
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro p _ hp
  exact coef_nulo_de_pares l D (by simpa only [mem_range,not_lt] using hp)

/-- D en el desarrollo de la covarianza C(X)=XD(X). -/
noncomputable def nucleoFormal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) (PowerSeries ℝ) :=
  bloque (b.map (PowerSeries.C : ℝ →+* PowerSeries ℝ)) * (1 + sigmaFormal b)⁻¹

theorem covarianza_factor_formal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Matrix ι ι ℝ) :
    sigmaFormal b * (1 + sigmaFormal b)⁻¹ = (PowerSeries.X : PowerSeries ℝ) • nucleoFormal b := by
  exact Matrix.smul_mul _ _ _

end Erdos725.Articulo1.Diagramas
