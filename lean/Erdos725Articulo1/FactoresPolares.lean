import Erdos725Articulo1.Coeficiente

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Factorización real con las raíces de los valores singulares repartidas entre ambos factores.
Las columnas correspondientes al valor cero se anulan sin tomar una inversa en ese subespacio. -/
theorem factorizacion_espectral_polar {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (σ : Fin n → ℝ) (U V : Matrix (Fin n) (Fin n) ℝ),
      U*Vᵀ=b ∧ Uᵀ*U=diagonal σ ∧ Vᵀ*V=diagonal σ ∧
      (∀ i, 0≤σ i ∧ σ i≤‖b‖) ∧ (∑ i, (σ i)^2)=(bᵀ*b).trace := by
  let H := (gram_semidefinida b).isHermitian
  let E : Matrix (Fin n) (Fin n) ℝ := H.eigenvectorUnitary
  let ev := H.eigenvalues
  let σ (i : Fin n) := Real.sqrt (ev i)
  let w (i : Fin n) := Real.sqrt (σ i)
  let P := b*E
  have hEE : E*Eᵀ=1 := by
    simpa only [E,← Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self H.eigenvectorUnitary
  have hEE' : Eᵀ*E=1 := by
    simpa only [E,← Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hspec : bᵀ*b = E*diagonal ev*Eᵀ := by
    simpa only [E,ev,Unitary.conjStarAlgAut_apply,Unitary.coe_star,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using H.spectral_theorem
  have hP : Pᵀ*P=diagonal ev := by
    dsimp [P]
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Eᵀ bᵀ b,hspec]
    simp only [Matrix.mul_assoc,hEE',Matrix.mul_one]
    rw [← Matrix.mul_assoc,hEE',Matrix.one_mul]
  have hσ (i : Fin n) : 0≤σ i ∧ σ i≤‖b‖ :=
    ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff).mpr ⟨norm_nonneg _,(espectro_gram b i).2⟩⟩
  have hsq (i : Fin n) : σ i^2=ev i := Real.sq_sqrt (espectro_gram b i).1
  have hw (i : Fin n) : w i*w i=σ i := (sq _).symm.trans (Real.sq_sqrt (hσ i).1)
  have hp0 (i j : Fin n) (h : w j=0) : P i j=0 := by
    have hs0 : ev j=0 := by rw [← hsq,← hw,h]; ring
    have hx := congrFun (congrFun hP j) j
    change (∑ t, P t j*P t j) = _ at hx
    rw [diagonal_apply_eq,hs0] at hx
    have ht := single_le_sum (s:=univ) (fun t _ => mul_self_nonneg (P t j)) (mem_univ i)
    rw [hx] at ht; nlinarith
  let W := diagonal w
  let D := diagonal (fun i => (w i)⁻¹)
  refine ⟨σ,P*D,E*W,?_,?_,?_,hσ,?_⟩
  · rw [transpose_mul, show Wᵀ=W from diagonal_transpose _, ← Matrix.mul_assoc]
    have hPD : P*D*W=P := by
      ext i j
      simp only [D,W,mul_diagonal]
      by_cases hw0 : w j=0
      · simp [hw0,hp0 i j hw0]
      · field_simp
    rw [hPD,show P=b*E from rfl,Matrix.mul_assoc,hEE,Matrix.mul_one]
  · rw [transpose_mul,show Dᵀ=D from diagonal_transpose _,← Matrix.mul_assoc,Matrix.mul_assoc D Pᵀ P,hP]
    simp only [D,diagonal_mul_diagonal]
    congr 1; funext i
    rw [← hsq,← hw]
    by_cases hh : w i=0
    · simp [hh]
    · field_simp
  · rw [transpose_mul,show Wᵀ=W from diagonal_transpose _,← Matrix.mul_assoc,Matrix.mul_assoc W Eᵀ E,hEE',Matrix.mul_one]
    simp only [W,diagonal_mul_diagonal]
    congr 1; funext i; exact hw i
  · simp_rw [hsq]
    rw [hspec,trace_mul_cycle,hEE',Matrix.one_mul,trace_diagonal]

end Erdos725.Articulo1
