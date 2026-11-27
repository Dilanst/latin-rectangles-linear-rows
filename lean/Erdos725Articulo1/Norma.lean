import Erdos725Articulo1.Matrices

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}

private theorem norma_proyeccion (hn : 0 < n) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - U n‖ ≤ 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu : U n * U n = U n := by
    ext i j
    simp [Matrix.mul_apply, U]
    field_simp
  have hs : (U n)ᴴ = U n := by ext i j; simp [U]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 - U n)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hs, sub_mul, mul_sub, hu,
    one_mul, mul_one, sub_self, sub_zero] at h
  nlinarith [sq_nonneg (‖(1 : Matrix (Fin n) (Fin n) ℝ) - U n‖ - 1)]

private theorem ocupada_suma_permutaciones (hσ : EsLatino σ) :
    Ocupada σ = ∑ r, (σ r).permMatrix ℝ := by
  classical
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : j ∈ Simbolos σ i
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hij
    subst j
    rw [Finset.sum_eq_single r]
    · simp [Ocupada, hij, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    · intro s _ hsr
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hσ s r hsr i]
    · simp
  · have h (r : Fin m) : σ r i ≠ j := fun e => hij (Finset.mem_image.mpr ⟨r, mem_univ _, e⟩)
    simp [Ocupada, hij, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, h]

/-- Primera desigualdad del lema 3.1(e). La norma es la de operador en el espacio euclídeo. -/
theorem norma_centrada_le_razon (hσ : EsLatino σ) (hm : m < n) :
    ‖Centrada σ‖ ≤ Razon m n := by
  have hd : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hm)
  have hA : ‖Ocupada σ‖ ≤ m := by
    rw [ocupada_suma_permutaciones hσ]
    calc
      _ ≤ ∑ r, ‖(σ r).permMatrix ℝ‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin m, (1 : ℝ) := sum_le_sum fun r _ => Matrix.permMatrix_l2_opNorm_le (σ r)
      _ = _ := by simp
  have hU : Ocupada σ * U n = (m : ℝ) • U n := by
    ext i j
    simp [Matrix.mul_apply, U, ← sum_mul, suma_ocupada_fila hσ, smul_eq_mul]
  have hid : (m : ℝ) • U n - Ocupada σ = -(Ocupada σ * (1 - U n)) := by
    rw [mul_sub, mul_one, hU, neg_sub]
  rw [centrada_matriz hm, norm_smul, hid, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1 / ((n : ℝ) - m)) * (‖Ocupada σ‖ * ‖1 - U n‖) :=
      mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (by positivity)
    _ ≤ (1 / ((n : ℝ) - m)) * ((m : ℝ) * 1) := by
      gcongr
      exact norma_proyeccion (Nat.zero_lt_of_lt hm)
    _ = _ := by unfold Razon; ring

private theorem norma_cuadrada_le_suma (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  let S := ∑ i, ∑ j, A i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnorm : ‖A‖ ≤ Real.sqrt S := by
    rw [Matrix.cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change (∑ i, (∑ j, A i j * x j) ^ 2) ≤ S * (∑ j, x j ^ 2)
    calc
      _ ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := (Finset.sum_mul ..).symm
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm).trans_eq (Real.sq_sqrt hS)

/-- Segunda desigualdad del lema 3.1(e), con la traza del cuadrado de la matriz de Gram. -/
theorem norma_cuarta_le_traza (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 4 ≤ ((Aᵀ * A) ^ 2).trace := by
  let B := Aᵀ * A
  have hb : Bᵀ = B := by simp [B, Matrix.transpose_mul]
  have hnorm : ‖B‖ = ‖A‖ * ‖A‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self A
  have ht : (B ^ 2).trace = ∑ i, ∑ j, B i j ^ 2 := by
    rw [sq, Matrix.trace]
    apply sum_congr rfl
    intro i _
    change (∑ j, B i j * B j i) = _
    apply sum_congr rfl
    intro j _
    have hij := congrArg (fun C : Matrix (Fin n) (Fin n) ℝ => C i j) hb
    change B j i = B i j at hij
    rw [hij, sq]
  change ‖A‖ ^ 4 ≤ (B ^ 2).trace
  rw [ht]
  calc
    _ = ‖B‖^2 := by rw [hnorm]; ring
    _ ≤ _ := norma_cuadrada_le_suma B

/-- Las dos cotas del lema 3.1(e) aplicadas a la matriz residual centrada. -/
theorem cotas_norma_centrada (hσ : EsLatino σ) (hm : m < n) :
    ‖Centrada σ‖ ≤ Razon m n ∧
    ‖Centrada σ‖ ^ 4 ≤ (((Centrada σ)ᵀ * Centrada σ) ^ 2).trace :=
  ⟨norma_centrada_le_razon hσ hm, norma_cuarta_le_traza _⟩

end Erdos725.Articulo1
