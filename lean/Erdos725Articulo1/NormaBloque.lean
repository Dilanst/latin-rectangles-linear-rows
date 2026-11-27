import Erdos725Articulo1.Coeficiente

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem cuadrados_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ∑ i, (A *ᵥ v) i ^ 2 ≤ ‖A‖^2 * ∑ i, v i ^ 2 := by
  let x := (EuclideanSpace.equiv ι ℝ).symm v
  have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (Matrix.l2_opNorm_mulVec A x)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hh
  simpa only [Real.norm_eq_abs, sq_abs] using hh

/-- Norma del bloque fuera de la diagonal en la factorización de B₀ [clase_b.tex:17–19]. -/
theorem norma_bloque_simetrico {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    ‖(Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ ≤ ‖b‖ := by
  let B₀ := (Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  have ht : ‖bᵀ‖ = ‖b‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose b
  change ‖B₀‖ ≤ _
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change (∑ i, (B₀ *ᵥ (fun j => x j)) i ^ 2) ≤ _
  rw [show B₀ = Matrix.fromBlocks 0 b bᵀ 0 from rfl, Matrix.fromBlocks_mulVec, zero_mulVec,
    zero_mulVec, zero_add, add_zero, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hl := cuadrados_mulVec b (fun j => x (.inr j))
  have hr := cuadrados_mulVec bᵀ (fun j => x (.inl j))
  rw [ht] at hr
  exact (add_le_add hl hr).trans_eq (add_comm _ _)

/-- La norma de B₀(I+B₀)⁻¹ es a lo sumo ρ/(1−ρ) [clase_b.tex:17–19]. -/
theorem norma_resolvente_bloque {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (h : ‖b‖ < 1) :
    let B₀ := (Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    ‖B₀ * (1+B₀)⁻¹‖ ≤ ‖b‖/(1-‖b‖) := by
  let B₀ := (Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  change ‖B₀ * (1+B₀)⁻¹‖ ≤ _
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    have hz : b = 0 := Subsingleton.elim _ _
    have hBz : B₀ = 0 := Subsingleton.elim _ _
    simp [hz, hBz]
  | inr he =>
    have hb : ‖B₀‖ ≤ ‖b‖ := norma_bloque_simetrico b
    have hh : ‖-B₀‖ < 1 := by simpa using hb.trans_lt h
    have hseries : (1+B₀)⁻¹ = ∑' i : ℕ, (-B₀)^i := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      simpa using (geom_series_eq_inverse (-B₀) hh).symm
    have hi : ‖(1+B₀)⁻¹‖ ≤ (1-‖B₀‖)⁻¹ := by
      rw [hseries]
      simpa using tsum_geometric_le_of_norm_lt_one (-B₀) hh
    calc
      _ ≤ ‖B₀‖ * ‖(1+B₀)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖b‖ * (1-‖b‖)⁻¹ := by
        exact mul_le_mul hb (hi.trans ((inv_le_inv₀ (sub_pos.mpr (hb.trans_lt h)) (sub_pos.mpr h)).mpr
          (sub_le_sub_left hb _))) (norm_nonneg _) (norm_nonneg _)
      _ = _ := (div_eq_mul_inv _ _).symm

/-- La forma cuadrática se controla en la norma euclídea [clase_b.tex:18–19]. -/
theorem forma_cuadratica_le_norma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    |∑ i, ∑ j, v i * A i j * v j| ≤ ‖A‖ * ∑ i, v i^2 := by
  have hs : 0 ≤ ∑ i, v i^2 := sum_nonneg fun i _ => sq_nonneg _
  have hdot : (∑ i, ∑ j, v i * A i j * v j) = ∑ i, v i * (A *ᵥ v) i := by
    apply sum_congr rfl
    intro i _
    simp only [mulVec, dotProduct, mul_sum, mul_assoc]
  rw [hdot]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hs)).mp
  rw [sq_abs, mul_pow]
  calc
    _ ≤ (∑ i, v i^2) * ∑ i, (A *ᵥ v) i^2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ i, v i^2) * (‖A‖^2 * ∑ i, v i^2) := mul_le_mul_of_nonneg_left (cuadrados_mulVec A v) hs
    _ = _ := by ring

end Erdos725.Articulo1
