import Erdos725Articulo1.RestosAccionH7
import Erdos725Articulo1.PrefactorSchurTorre
import Erdos725Articulo1.AccionInsercion

open Matrix Finset

namespace Erdos725.Articulo1

theorem log_uno_menos_pequeno {t : ℝ} (ht : 0≤t) (hu : t≤1/2) :
    |Real.log (1-t)|≤2*t := by
  have h := log_resto_delta_H7 (x:= -t) (by rwa [abs_neg,abs_of_nonneg ht])
  rw [← sub_eq_add_neg,sub_neg_eq_add,neg_sq] at h
  have htri := abs_sub_le (Real.log (1-t)) (-t) 0
  rw [sub_zero,sub_neg_eq_add,sub_zero,abs_neg,abs_of_nonneg ht] at htri
  nlinarith only [htri,h,mul_le_mul_of_nonneg_left hu ht,ht]

theorem cota_cDos_H7 {x : ℝ} (hx : 0≤x) (he : x≤1/8) : |cDosTorre x|≤(8/3)*x^2 := by
  have h1 : 0<1-x := by linarith
  have hden : (3/4:ℝ)≤(1-x)^2 := by nlinarith [sq_nonneg x]
  have hu : x^2/(1-x)^2≤(4/3)*x^2 := (div_le_iff₀ (sq_pos_of_pos h1)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg x)])
  have heq : (1-2*x)/(1-x)^2=1-x^2/(1-x)^2 := by field_simp; ring
  rw [cDosTorre,heq]
  apply (log_uno_menos_pequeno (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hu.trans (by
    nlinarith [pow_le_pow_left₀ hx he 2]))).trans
  linarith only [hu]

theorem cota_omega_frontera_H7 {p : ℝ} (hp : 0≤p) (hs : p≤1/8) :
    |kappaInsercion p+cDosTorre p/2|≤(4/3)*p^3 := by
  let f := fun x : ℝ => Real.log (1-2*x)/2-2*Real.log (1-x)-x
  have he : kappaInsercion p+cDosTorre p/2=f p := by
    simp only [kappaInsercion,cDosTorre,f,Real.log_div (by linarith : 1-2*p≠0)
      (pow_ne_zero 2 (by linarith : 1-p≠0)),Real.log_pow,Nat.cast_ofNat]
    ring
  have hb (sg : ℝ) (hsg : |sg|=1) : sg*f p≤(4/3)*p^3 := by
    let F := fun x => sg*f x-(4/3)*x^3
    have hd (x : ℝ) (h : x∈Set.Icc (0:ℝ) p) :
        HasDerivAt F (sg*(-2*x^2/((1-2*x)*(1-x)))-4*x^2) x := by
      have h1 : 0<1-2*x := by linarith [h.2]
      have h2 : 0<1-x := by linarith [h.2]
      have hf := ((((((hasDerivAt_id x).const_mul 2).const_sub 1).log h1.ne').div_const 2).sub
        ((((hasDerivAt_id x).const_sub 1).log h2.ne').const_mul 2)).sub (hasDerivAt_id x)
      have hF := (hf.const_mul sg).sub (((hasDerivAt_id x).pow 3).const_mul (4/3))
      convert hF using 1
      simp only [id_eq]
      field_simp [h1.ne',h2.ne']
      ring
    have hmono : AntitoneOn F (Set.Icc 0 p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      · exact fun x h => (hd _ h).continuousAt.continuousWithinAt
      · exact fun x h => (hd _ (interior_subset h)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hi : x∈Set.Icc (0:ℝ) p := interior_subset hx
        rw [(hd _ hi).deriv]
        have hden : (1/2:ℝ)≤(1-2*x)*(1-x) := by nlinarith [hi.2,sq_nonneg x]
        have hpos : 0<(1-2*x)*(1-x) := by linarith
        have h : |sg*(-2*x^2/((1-2*x)*(1-x)))|≤4*x^2 := by
          rw [abs_mul,hsg,one_mul,abs_div,abs_of_pos hpos,abs_of_nonpos (by nlinarith [sq_nonneg x] : -2*x^2≤0),
            div_le_iff₀ hpos]
          nlinarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg x)]
        linarith only [(abs_le.mp h).2]
    have h := hmono (show 0∈Set.Icc (0:ℝ) p from ⟨le_rfl,hp⟩) (show p∈Set.Icc (0:ℝ) p from ⟨hp,le_rfl⟩) hp
    simpa [F,f,sub_nonpos] using h
  rw [he]
  apply abs_le.mpr
  constructor <;> linarith only [hb 1 (by norm_num),hb (-1) (by norm_num)]

end Erdos725.Articulo1
