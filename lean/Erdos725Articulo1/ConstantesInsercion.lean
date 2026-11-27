import Erdos725Articulo1.WardInsercion
import Erdos725Articulo1.CotasNewton

open Finset Matrix
namespace Erdos725.Articulo1

/-- Cotas del menor en la parte (a) de ap_estabilidad.tex:64–69. -/
theorem precisiones_menor {k C H γ p p' t : ℝ} (hk : 1<k) (hC : 0≤C) (hH : 2≤H)
    (hg : 0<γ) (hsize : 34*H*C/γ≤k) (hp : p≤C/k) (hp' : p'≤(109/100)*p)
    (ht : t≤(7/6)*C/k) : p'≤(5/4)*C/(k-1) ∧ (88/100)*γ≤(9/10)*(γ-t) := by
  have hk0 : 0<k := by linarith
  have hul := (div_le_iff₀ hg).mp hsize
  have h2 : 68*C≤k*γ := by nlinarith only [hul,mul_le_mul_of_nonneg_right hH hC]
  have ht' : t≤γ/58 := by
    have h := (le_div_iff₀ hk0).mp ht
    apply (le_of_mul_le_mul_right (a:=k) _ hk0)
    nlinarith only [h,h2,hC]
  constructor
  · apply hp'.trans
    apply (le_div_iff₀ (by linarith : 0<k-1)).mpr
    have h := mul_le_mul_of_nonneg_right hp (by linarith : 0≤k-1)
    have hrel : C/k*(k-1)≤C := by field_simp; linarith
    linarith [h.trans hrel]
  · linarith

/-- Variación de los términos de Green en la suma de Ward, ap_estabilidad.tex:69–75. -/
theorem coste_green_en_ward {ι : Type*} [Fintype ι] (w ε g g' : ι → ℝ) {C K a : ℝ}
    (hK : 0<K) (hC : 0≤C) (ha : 0≤a) (hw : ∀ i, 0≤w i) (hm : ∑ i,w i≤(7/6)*K)
    (he : ∀ i, |ε i|≤a/K) (hg : ∀ i, |g' i-g i|≤4*C/K^2) :
    |∑ i,w i*ε i*(g' i-g i)|≤((14/3)*C*a)/K^2 := by
  calc
    _ ≤ ∑ i, |w i*ε i*(g' i-g i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,w i*((a/K)*(4*C/K^2)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_of_nonneg (hw i),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (he i) (hg i) (abs_nonneg _) (by positivity)) (hw i)
    _ ≤ ((7/6)*K)*((a/K)*(4*C/K^2)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp; ring

/-- Rectificación de las dos constantes del argumento de H.7, ap_estabilidad.tex:76–82. -/
theorem tasas_insercion_precisas {p s : ℝ} (hp : 0≤p) (hs : p≤1/41) (hu : |s|≤1/8) :
    derivPesoTorre p-1≤3*p ∧
    (let t:=p*(1-p)*Real.exp s; 1+2*t/(1-4*t)≤107/100) := by
  have hd : 0<1-2*p := by linarith
  constructor
  · have he : derivPesoTorre p-1=2*p*(1-p)/(1-2*p)^2 := by unfold derivPesoTorre; field_simp; ring
    rw [he,div_le_iff₀ (sq_pos_of_pos hd)]
    nlinarith only [mul_nonneg hp (show 0≤1-10*p by linarith),pow_nonneg hp 3]
  · let t := p*(1-p)*Real.exp s
    have hbound := Real.exp_bound_div_one_sub_of_interval (abs_nonneg s) (hu.trans_lt (by norm_num))
    have hex : Real.exp s≤8/7 := calc
      _ ≤ Real.exp |s| := Real.exp_le_exp.mpr (le_abs_self _)
      _ ≤ _ := hbound.trans ((div_le_iff₀ (by linarith : 0<1-|s|)).mpr (by linarith))
    have hw : 0≤p*(1-p) := mul_nonneg hp (by linarith)
    have ht : t≤8/(7*41) := by dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_left hex hw,hs,sq_nonneg p]
    change 1+2*t/(1-4*t)≤_
    have hv := (div_le_iff₀ (by linarith : 0<1-4*t)).mpr (show 2*t≤(7/100)*(1-4*t) by linarith)
    linarith

end Erdos725.Articulo1
