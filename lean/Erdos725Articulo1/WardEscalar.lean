import Erdos725Articulo1.WardInsercion

open Finset Matrix
namespace Erdos725.Articulo1

private theorem diferencia_inversos {x y : ℝ} (hx : 3/4≤x) (hy : 3/4≤y) :
    |1/y-1/x|≤2*|x-y| := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  rw [show 1/y-1/x=(x-y)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos hx0 hy0),div_le_iff₀ (mul_pos hx0 hy0)]
  have hh := mul_le_mul hx hy (by norm_num) hx0.le
  nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem cambio_datos_ward {x y : ℝ} (hx1 : x≤1/8) (hy1 : y≤1/8) :
    |derivLogTorre y-derivLogTorre x|≤12*|x-y| ∧
    |derivPesoTorre y-derivPesoTorre x|≤8*|x-y| ∧
    |(1-y)/(2*(1-2*y))-(1-x)/(2*(1-2*x))|≤|x-y| ∧
    |(1-y)/(2*(1-2*y))|≤1 ∧ |derivPesoTorre y|≤2 := by
  have h1 {z : ℝ} (h : z≤1/8) : 0<1-2*z := by linarith
  have h2 {z : ℝ} (h : z≤1/8) : 0<1-z := by linarith
  have hlog {z : ℝ} (h : z≤1/8) : derivLogTorre z=2*(1/(1-z))-2*(1/(1-2*z)) := by
    unfold derivLogTorre
    field_simp [(h1 h).ne',(h2 h).ne']; ring
  have hder {z : ℝ} (h : z≤1/8) : derivPesoTorre z=(1+(1/(1-2*z))^2)/2 := by
    unfold derivPesoTorre
    field_simp [(h1 h).ne',show 1-z*2≠0 by linarith]; ring
  have ha {z : ℝ} (h : z≤1/8) : (1-z)/(2*(1-2*z))=(1+1/(1-2*z))/4 := by
    field_simp [(h1 h).ne',show 1-z*2≠0 by linarith]; ring
  have hi {z : ℝ} (h : z≤1/8) : 1/(1-2*z)≤4/3 := by rw [div_le_iff₀ (h1 h)]; linarith
  have hr := diferencia_inversos (x:=1-x) (y:=1-y) (by linarith) (by linarith)
  have hs := diferencia_inversos (x:=1-2*x) (y:=1-2*y) (by linarith) (by linarith)
  rw [show 1-x-(1-y)= -(x-y) by ring,abs_neg] at hr
  rw [show 1-2*x-(1-2*y)= -(2*(x-y)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have hi0 {z : ℝ} (h : z≤1/8) : 0≤1/(1-2*z) := (one_div_pos.mpr (h1 h)).le
  have hq : |(1/(1-2*y))^2-(1/(1-2*x))^2| ≤ (4*|x-y|)*(8/3) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (hi0 hy1) (hi0 hx1))]
    rw [mul_comm (1/(1-2*y)+1/(1-2*x))]
    exact mul_le_mul (by linarith only [hs]) (by linarith only [hi hy1,hi hx1]) (add_nonneg (hi0 hy1) (hi0 hx1))
      (by positivity)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hlog hy1,hlog hx1,show 2*(1/(1-y))-2*(1/(1-2*y))-(2*(1/(1-x))-2*(1/(1-2*x)))=
      2*((1/(1-y))-(1/(1-x)))-2*((1/(1-2*y))-(1/(1-2*x))) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hr,hs]
  · rw [hder hy1,hder hx1,show (1+(1/(1-2*y))^2)/2-(1+(1/(1-2*x))^2)/2=
        ((1/(1-2*y))^2-(1/(1-2*x))^2)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hq,abs_nonneg (x-y)]
  · rw [ha hy1,ha hx1,show (1+1/(1-2*y))/4-(1+1/(1-2*x))/4=(1/(1-2*y)-1/(1-2*x))/4 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [hs]
  · rw [ha hy1,abs_of_nonneg (by linarith only [hi0 hy1] : 0≤(1+1/(1-2*y))/4)]
    linarith only [hi hy1]
  · rw [hder hy1,abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul (hi hy1) (hi hy1) (hi0 hy1) (by norm_num : (0:ℝ)≤4/3)]

theorem diferencia_epsilon_ward {x y a b : ℝ} (hx1 : x≤1/8) (hy1 : y≤1/8)
    (ha : |a|≤3) : |(derivLogTorre y+derivPesoTorre y*b-2)-(derivLogTorre x+derivPesoTorre x*a-2)|≤
      36*|x-y|+2*|b-a| := by
  obtain ⟨hL,hD,_,_,hd⟩ := cambio_datos_ward hx1 hy1
  rw [show (derivLogTorre y+derivPesoTorre y*b-2)-(derivLogTorre x+derivPesoTorre x*a-2)=
    (derivLogTorre y-derivLogTorre x)+(derivPesoTorre y-derivPesoTorre x)*a+derivPesoTorre y*(b-a) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul]
  nlinarith only [hL,mul_le_mul hD ha (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_right hd (abs_nonneg (b-a))]

end Erdos725.Articulo1
