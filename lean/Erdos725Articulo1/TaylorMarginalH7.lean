import Erdos725Articulo1.SumaFirmadaInsercion
import Erdos725Articulo1.PrefactorSchurTorre

open Matrix Finset

namespace Erdos725.Articulo1

noncomputable def logLocalH7 (p : ℝ) := Real.log (1-2*p)-2*Real.log (1-p)

theorem logLocal_real_H7 {p : ℝ} (hp : p≤1/8) : cDosTorre p=logLocalH7 p := by
  unfold cDosTorre logLocalH7
  rw [Real.log_div (by linarith) (pow_ne_zero _ (by linarith : 1-p≠0)),Real.log_pow]
  norm_num

private theorem pendientes_marginales {x : ℝ} (hx : 0≤x) (hs : x≤1/8) :
    |-(derivLogTorre x)/2-x|≤6*x^2 ∧ |derivPesoTorre x-1-2*x|≤12*x^2 := by
  have h1 : 0<1-2*x := by linarith
  have h2 : 0<1-x := by linarith
  have hh : 1/2≤(1-2*x)*(1-x) := by
    nlinarith only [hs,sq_nonneg x]
  have hv : 1/2≤(1-2*x)^2 := (by norm_num : (1/2:ℝ)≤(3/4)^2).trans
    (pow_le_pow_left₀ (by norm_num) (show 3/4≤1-2*x by linarith) _)
  have he : -(derivLogTorre x)/2-x=x^2*(3-2*x)/((1-2*x)*(1-x)) := by
    unfold derivLogTorre
    field_simp [h1.ne',h2.ne']
    ring
  have he' : derivPesoTorre x-1-2*x=x^2*(6-8*x)/(1-2*x)^2 := by
    unfold derivPesoTorre
    field_simp [h1.ne']
    ring
  constructor
  · rw [he,abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_pos h1 h2).le),div_le_iff₀ (mul_pos h1 h2)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x),pow_nonneg hx 3]
  · rw [he',abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)),div_le_iff₀ (sq_pos_of_pos h1)]
    nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg x),pow_nonneg hx 3]

theorem errores_marginales_H7 {p q a : ℝ} (hp : 0≤p) (hq : 0≤q) (hpa : p≤a) (hqa : q≤2*a)
    (he : 2*a≤1/8) :
    |-(cDosTorre q-cDosTorre p)/2-p*(q-p)|≤(24*a^2+|q-p|)*|q-p| ∧
      |(excesoPesoH7 q-excesoPesoH7 p)-2*p*(q-p)|≤(48*a^2+2*|q-p|)*|q-p| := by
  let I := Set.Icc (min p q) (max p q)
  have hpi : p∈I := ⟨min_le_left ..,le_max_left ..⟩
  have hqi : q∈I := ⟨min_le_right ..,le_max_right ..⟩
  have hh (x : ℝ) (hx : x∈I) : 0≤x ∧ x≤2*a ∧ |x-p|≤|q-p| := by
    refine ⟨(le_min hp hq).trans hx.1,hx.2.trans (max_le (by linarith) hqa),?_⟩
    rcases le_total p q with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr ((min_eq_left h) ▸ hx.1))]
      linarith [show x≤q from (max_eq_right h) ▸ hx.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr ((max_eq_left h) ▸ hx.2))]
      linarith [show q≤x from (min_eq_right h) ▸ hx.1]
  have hB (x) (hx : x∈I) := pendientes_marginales (hh x hx).1 ((hh x hx).2.1.trans he)
  have h1 (x) (hx : x∈I) : HasDerivAt (fun t => -(logLocalH7 t)/2-p*t) (-(derivLogTorre x)/2-p) x :=
    (((derivadas_insercion ((hh x hx).2.1.trans he)).2.neg.div_const 2).sub (by simpa using (hasDerivAt_id x).const_mul p))
  have h2 (x) (hx : x∈I) : HasDerivAt (fun t => excesoPesoH7 t-2*p*t) (derivPesoTorre x-1-2*p) x :=
    (((derivadas_insercion ((hh x hx).2.1.trans he)).1.sub (hasDerivAt_id x)).sub (by simpa using (hasDerivAt_id x).const_mul (2*p)))
  have ht1 (x) (hx : x∈I) : |-(derivLogTorre x)/2-p|≤24*a^2+|q-p| := by
    have h := abs_add_le (-(derivLogTorre x)/2-x) (x-p)
    rw [sub_add_sub_cancel] at h
    nlinarith only [h,(hB x hx).1,(hh x hx).2.2,pow_le_pow_left₀ (hh x hx).1 (hh x hx).2.1 2]
  have ht2 (x) (hx : x∈I) : |derivPesoTorre x-1-2*p|≤48*a^2+2*|q-p| := by
    have h := abs_add_le (derivPesoTorre x-1-2*x) (2*(x-p))
    rw [show derivPesoTorre x-1-2*x+2*(x-p)=derivPesoTorre x-1-2*p by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    nlinarith only [h,(hB x hx).2,(hh x hx).2.2,pow_le_pow_left₀ (hh x hx).1 (hh x hx).2.1 2]
  obtain ⟨hpa',hqa'⟩ : p≤1/8 ∧ q≤1/8 := ⟨(hh p hpi).2.1.trans he,(hh q hqi).2.1.trans he⟩
  rw [logLocal_real_H7 hqa',logLocal_real_H7 hpa']
  have hA := (convex_Icc (min p q) (max p q)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (h1 x hx).hasDerivWithinAt) ht1 hpi hqi
  have hC := (convex_Icc (min p q) (max p q)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (h2 x hx).hasDerivWithinAt) ht2 hpi hqi
  constructor
  · apply le_trans (le_of_eq ?_) hA
    rw [Real.norm_eq_abs]
    congr 1
    ring
  · apply le_trans (le_of_eq ?_) hC
    rw [Real.norm_eq_abs]
    congr 1
    ring

end Erdos725.Articulo1
