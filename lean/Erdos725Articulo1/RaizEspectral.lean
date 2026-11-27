import Erdos725Articulo1.ColasClase

open Finset Matrix

namespace Erdos725.Articulo1

variable {K : ℕ}

/-- Rama del inverso de h normalizada en el origen. -/
noncomputable def raizEspectral (σ : Fin K→ℝ) (z : ℂ) :=
  ∏ i, (1-z^2*(σ i:ℂ)^2)^((1/2:ℝ):ℂ)

@[simp] theorem raizEspectral_cero (σ : Fin K→ℝ) : raizEspectral σ 0=1 := by simp [raizEspectral]

private theorem determinante_gram_c {A B : Matrix (Fin K) (Fin K) ℂ} {s : Fin K→ℂ}
    (hA : Aᵀ*A=diagonal s) (hB : Bᵀ*B=diagonal s) (u : ℂ) :
    (1-u • ((A*Bᵀ)ᵀ*(A*Bᵀ))).det = ∏ i, (1-u*s i^2) := by
  let T := diagonal s
  have hg : ((A*Bᵀ)ᵀ*(A*Bᵀ)) = B*(T*Bᵀ) := by
    rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc Aᵀ,hA]
  rw [hg,← Matrix.mul_smul,det_one_sub_mul_comm,Matrix.smul_mul,mul_assoc,hB]
  have hd : (1-u • (T*diagonal s)) = diagonal (fun i => 1-u*s i^2) := by
    ext i j
    by_cases h : i=j <;> simp [T,diagonal_mul_diagonal,h,pow_two]
  rw [hd,det_diagonal]

theorem raizEspectral_cuadrado (b A B : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ)
    (hab : A*Bᵀ=b) (hA : Aᵀ*A=diagonal σ) (hB : Bᵀ*B=diagonal σ) (z : ℂ) :
    raizEspectral σ z ^ 2 = (1-z^2 • (bᵀ*b).map Complex.ofRealHom).det := by
  let c := Complex.ofRealHom
  have hA' : (A.map c)ᵀ*A.map c=diagonal (fun i => (σ i:ℂ)) := by
    rw [← transpose_map,← Matrix.map_mul,hA]
    ext i j
    by_cases h : i=j <;> simp [h,c]
  have hB' : (B.map c)ᵀ*B.map c=diagonal (fun i => (σ i:ℂ)) := by
    rw [← transpose_map,← Matrix.map_mul,hB]
    ext i j
    by_cases h : i=j <;> simp [h,c]
  have hm : (bᵀ*b).map c = (A.map c*(B.map c)ᵀ)ᵀ*(A.map c*(B.map c)ᵀ) := by
    simp [← hab,Matrix.map_mul,transpose_map]
  rw [show (bᵀ*b).map Complex.ofRealHom = _ from hm,determinante_gram_c hA' hB' (z^2)]
  unfold raizEspectral
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem cota_raizEspectral (σ : Fin K→ℝ) (z : ℂ) :
    ‖raizEspectral σ z‖ ≤ Real.exp (‖z‖^2*(∑ i, (σ i)^2)/2) := by
  have hc (i : Fin K) : ‖1-z^2*(σ i:ℂ)^2‖ ≤ 1+‖z‖^2*(σ i)^2 := by
    apply (norm_sub_le (1:ℂ) (z^2*(σ i:ℂ)^2)).trans_eq
    rw [norm_one,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h1 (i : Fin K) : ‖(1-z^2*(σ i:ℂ)^2)^((1/2:ℝ):ℂ)‖ ≤ Real.exp (‖z‖^2*(σ i)^2/2) := by
    rw [Complex.norm_cpow_real,← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le,(hc i).trans ?_⟩
    rw [← Real.exp_nat_mul]
    norm_num
    rw [show 2*(‖z‖^2*(σ i)^2/2)=‖z‖^2*(σ i)^2 by ring]
    linarith [Real.add_one_le_exp (‖z‖^2*(σ i)^2)]
  rw [raizEspectral,norm_prod, mul_sum,sum_div,Real.exp_sum]
  exact prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => h1 i)

theorem derivable_raizEspectral (σ : Fin K→ℝ) (z : ℂ) (h : ∀i, ‖z‖*|σ i|<1) :
    DifferentiableAt ℂ (raizEspectral σ) z := by
  have hf (i : Fin K) : DifferentiableAt ℂ (fun w : ℂ => (1-w^2*(σ i:ℂ)^2)^((1/2:ℝ):ℂ)) z := by
    apply DifferentiableAt.cpow_const
    · fun_prop
    · have h0 : ‖z^2*(σ i:ℂ)^2‖ < 1 := by
        rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,← mul_pow]
        nlinarith only [mul_pos (sub_pos.mpr (h i)) (show 0<1+‖z‖*|σ i| by positivity)]
      apply Or.inl
      simp only [Complex.sub_re,Complex.one_re]
      linarith [Complex.re_le_norm (z^2*(σ i:ℂ)^2)]
  unfold raizEspectral
  generalize (univ : Finset (Fin K)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi hS => simp only [prod_insert hi]; exact (hf i).mul hS

end Erdos725.Articulo1
