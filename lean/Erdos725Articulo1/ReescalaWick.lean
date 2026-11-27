import Erdos725Articulo1.FactoresWick
import Erdos725Articulo1.CovarianzaFormal

open Finset PowerSeries Matrix

namespace Erdos725.Articulo1.Diagramas

private theorem map_wick {ι R S : Type*} [CommRing R] [CommRing S] (F : R →+* S) (B : ι → ι → R)
    (p : ℕ) (l : List ι) : F (wick B p l) = wick (fun i j => F (B i j)) p l := by
  induction p generalizing l with
  | zero => cases l <;> simp [wick]
  | succ p ih =>
    cases l with
    | nil => simp [wick]
    | cons a l =>
      simp [wick,map_list_sum,List.map_map,Function.comp_def,ih]

private theorem reescala_terminos {ι : Type*} [Fintype ι] (s : ℝ) (l : List ι)
    (D : ι → ι → PowerSeries ℝ) (p : ℕ) : rescale s (terminosPares l D p) =
      terminosPares l (fun a b => rescale s (D a b)) p := by
  classical
  unfold terminosPares
  rw [map_sum]
  apply sum_congr rfl
  intro g _
  dsimp only
  split_ifs
  · rw [map_mul,map_wick,IsScalarTower.algebraMap_apply ℚ ℝ (PowerSeries ℝ)]
    have he (u : ℝ) : rescale s (C u) = C u := by
      ext n; cases n <;> simp [coeff_rescale,coeff_C]
    rw [algebraMap_eq,he]
  · rw [map_zero]

theorem reescala_serie {ι : Type*} [Fintype ι] (s : ℝ) (l : List ι) (D : ι → ι → PowerSeries ℝ) :
    serieDiagramas l (fun a b => C s * rescale s (D a b)) = rescale s (serieDiagramas l D) := by
  have he : (fun a b => X*(C s * rescale s (D a b))) =
      (fun a b => rescale s (X*D a b)) := by
    funext a b
    rw [map_mul,rescale_X]
    ring
  ext n
  rw [coeff_rescale,serieDiagramas,coeff_mk,serieDiagramas,coeff_mk,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [he,← reescala_terminos,coeff_rescale]

noncomputable def nucleoEscalado {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (i j : Fin n ⊕ Fin n) : PowerSeries ℝ := C s * rescale s (nucleoFormal b i j)

theorem reescala_wickFormal {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    serieDiagramas (univ : Finset (Fin n ⊕ Fin n)).toList (nucleoEscalado b s) =
      rescale s (wickFormal b) := reescala_serie _ _ _

theorem propagador_escalado {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (i j : Fin n ⊕ Fin n) : X*nucleoEscalado b s i j =
      rescale s ((sigmaFormal b*(1+sigmaFormal b)⁻¹) i j) := by
  rw [covarianza_factor_formal,Matrix.smul_apply,smul_eq_mul,map_mul,rescale_X,nucleoEscalado]
  ring

theorem Mayorada.reescala {r q A s : ℝ} {f : PowerSeries ℝ} (h : Mayorada q f A)
    (hr : 0≤r) (hs : r*|s|≤q) : Mayorada r (rescale s f) A := by
  have hh (m : ℕ) : pesoCoef r (rescale s f) m ≤ pesoCoef q f m := by
    simp only [pesoCoef,coeff_rescale,abs_mul,abs_pow]
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr (abs_nonneg _)) hs _) (abs_nonneg _)
  have ht := h.1.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hr _) (abs_nonneg _)) hh
  exact ⟨ht,(ht.tsum_le_tsum hh h.1).trans h.2⟩

end Erdos725.Articulo1.Diagramas
