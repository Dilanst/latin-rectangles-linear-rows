import Erdos725Articulo1.GammaColas

open Set MeasureTheory

namespace Erdos725.Articulo1

private theorem log_bajo {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    Real.log y - (y-1) ≤ -(y-1)^2/2 := by
  let F := fun v : ℝ => v-1-(v-1)^2/2-Real.log v
  have hd (v : ℝ) (hv : 0<v) : HasDerivAt F (-(v-1)^2/v) v := by
    have h := (((hasDerivAt_id v).sub_const 1).sub
      ((((hasDerivAt_id v).sub_const 1).pow 2).div_const 2)).sub (Real.hasDerivAt_log hv.ne')
    convert h using 1
    dsimp [F]
    field_simp
    ring
  have hm : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun v hv => (hd v hv).continuousAt.continuousWithinAt
    · exact fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv0 : 0<v := interior_subset hv
      rw [(hd v hv0).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hv0.le
  have h := hm hy (show (1:ℝ) ∈ Ioi 0 by norm_num) hy1
  norm_num [F] at h
  linarith

private theorem log_alto {y : ℝ} (hy : 1≤y) :
    Real.log y - (y-1) ≤ -(y-1)^2/(2*y) := by
  have hy0 : 0<y := by linarith
  let F := fun v : ℝ => v-v⁻¹-2*Real.log v
  have hd (v : ℝ) (hv : 0<v) : HasDerivAt F ((v-1)^2/v^2) v := by
    have h := ((hasDerivAt_id v).sub ((hasDerivAt_id v).inv hv.ne')).sub
      ((Real.hasDerivAt_log hv.ne').const_mul 2)
    convert h using 1
    dsimp [F]
    field_simp
    ring
  have hm : MonotoneOn F (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun v hv => (hd v hv).continuousAt.continuousWithinAt
    · exact fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [(hd v (interior_subset hv)).deriv]
      positivity
  have h := hm (show (1:ℝ) ∈ Ioi 0 by norm_num) hy0 hy
  norm_num [F] at h
  field_simp at h ⊢
  nlinarith

private theorem gamma_chernoff_comun (K : ℕ) (S : Set ℝ) (hS : MeasurableSet S)
    {y : ℝ} (hy : 0<y)
    (hs : ∀t∈S, (1-1/y)*(((K:ℝ)+1)*y) ≤ (1-1/y)*t) :
    probGamma K S ≤ Real.exp (((K:ℝ)+1)*(Real.log y-(y-1))) := by
  have h := gamma_markov K S hS (show 1-1/y<1 from sub_lt_self _ (one_div_pos.mpr hy)) hs
  apply h.trans_eq
  rw [show 1/(1-(1-1/y))=y by field_simp; ring]
  rw [← Real.exp_log hy,← Real.exp_nat_mul,← Real.exp_add,Real.exp_log hy]
  congr 1
  push_cast
  field_simp
  ring

/-- Cola inferior de la gamma de media K+1, para una desviación relativa x. -/
theorem gamma_chernoff_inferior (K : ℕ) {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    probGamma K (Iic (((K:ℝ)+1)*(1-x))) ≤ Real.exp (-((K:ℝ)+1)*x^2/2) := by
  have hy : 0<1-x := by linarith
  have ht : 1-1/(1-x) ≤ 0 := by apply sub_nonpos.mpr; apply (le_div_iff₀ hy).mpr; linarith
  apply (gamma_chernoff_comun K _ measurableSet_Iic hy
    (fun t h => mul_le_mul_of_nonpos_left h ht)).trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (log_bajo hy (by linarith)) (show 0≤(K:ℝ)+1 by positivity)
  linarith [show -((1-x-1)^2)/2 = -x^2/2 by ring]

/-- Cola superior de la gamma de media K+1. -/
theorem gamma_chernoff_superior (K : ℕ) {x : ℝ} (hx : 0≤x) :
    probGamma K (Ici (((K:ℝ)+1)*(1+x))) ≤ Real.exp (-((K:ℝ)+1)*x^2/(2+2*x)) := by
  have hy : 0<1+x := by linarith
  have ht : 0≤1-1/(1+x) := by apply sub_nonneg.mpr; apply (div_le_iff₀ hy).mpr; linarith
  apply (gamma_chernoff_comun K _ measurableSet_Ici hy
    (fun t h => mul_le_mul_of_nonneg_left h ht)).trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (log_alto (show 1≤1+x by linarith)) (show 0≤(K:ℝ)+1 by positivity)
  convert h using 1
  ring

end Erdos725.Articulo1
