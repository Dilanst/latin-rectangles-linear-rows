import Erdos725Articulo1.AccionInsercion
import Erdos725Articulo1.HijoGreen
import Erdos725Articulo1.GreenFilaMarcada

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def valorDualRel (x y : ℝ) :=
  y*Real.log (y/x)-(1-y)*Real.log ((1-y)/(1-x))+2*(x-y)

private theorem resto_log_simetrico {t : ℝ} (ht : |t|≤1/2) :
    |Real.log (1+t)-t+t^2/2|≤2*|t|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
  norm_num [sum_range_succ,abs_neg] at h
  apply le_trans _ ((div_le_iff₀ (by linarith : 0<1-|t|)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg (abs_nonneg t) 3)]) :
    |t|^3/(1-|t|)≤2*|t|^3)
  convert h using 2
  ring

private noncomputable def entradaDual (t : ℝ) := (1+t)*Real.log (1+t)-t
private theorem resto_entrada_dual {t : ℝ} (ht : |t|≤1/2) :
    |entradaDual t-t^2/2|≤4*|t|^3 := by
  have he : entradaDual t-t^2/2=(1+t)*(Real.log (1+t)-t+t^2/2)-t^3/2 := by unfold entradaDual; ring
  have hb : |1+t|≤3/2 := (abs_add_le 1 t).trans (by simpa using show 1+|t|≤3/2 by linarith)
  rw [he]; apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_le_mul hb (resto_log_simetrico ht) (abs_nonneg _) (by norm_num : (0:ℝ)≤3/2),
    pow_nonneg (abs_nonneg t) 3]

/-- La variación dual con dos marginales cercanas se desarrolla en su diferencia relativa,
incluido el peso nulo, que contribuye cero. -/
theorem resto_dual_casilla {p q t u : ℝ} (hp : 0≤p) (hu : p≤u) (hs : u≤1/8)
    (ht : 0≤t) (hl : t≤1/2) (h : |q-p|≤p*t) :
    |valorDualRel p q-(q-p)^2/(2*p)|≤p*(8*t^3+u*t^2) := by
  rcases hp.eq_or_lt with hz | hpos
  · have hq : q=0 := by rw [← hz,zero_mul,sub_zero,abs_nonpos_iff] at h; exact h
    simp [valorDualRel,← hz,hq]
  have h1 : 0<1-p := by linarith
  let x := (q-p)/p
  let y := -(q-p)/(1-p)
  have hx : |x|≤t := by dsimp [x]; rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]; linarith
  have hy : |y|≤t := by
    dsimp [y]; rw [abs_div,abs_neg,abs_of_pos h1,div_le_iff₀ h1]
    exact h.trans (by nlinarith only [mul_nonneg ht (by linarith : 0≤1-2*p)])
  have hy' : (1-p)*|y|=|q-p| := by dsimp [y]; rw [abs_div,abs_neg,abs_of_pos h1]; field_simp
  have hyn : (1-p)*|y|^3≤p*t^3 := calc
    (1-p)*|y|^3 = ((1-p)*|y|)*|y|^2 := by ring
    _ ≤ (p*t)*t^2 := by rw [hy']; exact mul_le_mul h (pow_le_pow_left₀ (abs_nonneg _) hy 2)
                                (sq_nonneg _) (mul_nonneg hp ht)
    _ = _ := by ring
  have ysq : (1-p)*y^2/2≤p*u*t^2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    have hm : (p*t)^2≤(p*u)*t^2 := by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp) (sq_nonneg t)]
    have hsmall : (q-p)^2/(2*(1-p))≤p*u*t^2 := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [h2.trans hm,mul_nonneg (mul_nonneg (mul_nonneg hp (hp.trans hu)) (sq_nonneg t)) (by linarith : 0≤1-2*p)])
    convert hsmall using 1; dsimp [y]; field_simp
  have eqn : valorDualRel p q-(q-p)^2/(2*p)=
      p*(entradaDual x-x^2/2)-(1-p)*(entradaDual y-y^2/2)-(1-p)*y^2/2 := by
    have rx : q/p=1+x := by dsimp [x];field_simp;ring
    have ry : (1-q)/(1-p)=1+y := by dsimp [y];field_simp;ring
    rw [valorDualRel,rx,ry]
    unfold entradaDual
    dsimp only [x,y]; field_simp; ring
  have hX := (resto_entrada_dual (hx.trans hl)).trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by norm_num)
  have hY := resto_entrada_dual (hy.trans hl)
  rw [eqn]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos h1,abs_of_nonneg (by positivity : 0≤(1-p)*y^2/2)]
  nlinarith only [mul_le_mul_of_nonneg_left hX hp,mul_le_mul_of_nonneg_left hY h1.le,hyn,ysq]

end Erdos725.Articulo1
