import Erdos725Articulo1.DeltaExacta

open Finset Matrix

namespace Erdos725.Articulo1

private theorem exp_resto_tres {s : ℝ} (hs : |s|≤1) :
    |Real.exp s-(1+s+s^2/2)|≤|s|^3 := by
  have h := Real.exp_bound hs (by norm_num : 0<(3:ℕ))
  norm_num [sum_range_succ,Nat.factorial] at h
  apply le_trans _ (show |s|^3*4/18≤|s|^3 by linarith [pow_nonneg (abs_nonneg s) 3])
  convert h using 1
  ring

private theorem omega_resto {x : ℝ} (hx : 0≤x) (h1 : x≤1/4) :
    |omegaTorre x+(2/3)*x^3|≤20*x^4 := by
  have help (v : ℝ) (h : 0≤v) (hv : v≤1/2) :
      |Real.log (1-v)+v+v^2/2+v^3/3|≤2*v^4 := by
    have hh := Real.abs_log_sub_add_sum_range_le (by rw [abs_of_nonneg h]; linarith : |v|<1) 3
    norm_num [sum_range_succ,abs_of_nonneg h] at hh
    apply le_trans _ ((div_le_iff₀ (by linarith : 0<1-v)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hv (pow_nonneg h 4)]) : v^4/(1-v)≤2*v^4)
    convert hh using 1
    ring
  let h (v : ℝ) := Real.log (1-v)+v+v^2/2+v^3/3
  have h2 : |h (2*x)|≤2*(2*x)^4 := help _ (by positivity) (by linarith)
  have h3 : |h x|≤2*x^4 := help _ hx (by linarith)
  have he : omegaTorre x+(2/3)*x^3=h (2*x)/2-2*h x := by dsimp [omegaTorre,h]; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  nlinarith only [h2,h3]

/-- Aproximación cúbica de la rama pequeña y de su peso hessiano, en la variable t=p(1-p). -/
theorem expansions_rama_torre {p t : ℝ} (hp : 0≤p) (hsmall : p≤1/4) (he : t=p*(1-p)) :
    |p-(t+t^2+2*t^3)|≤8*p^4 ∧ |pesoTorre p-(t+2*t^2+6*t^3)|≤248*p^4 := by
  have h1 : p≤1 := by linarith
  have hp2 : p^2≤1 := by simpa using pow_le_pow_left₀ hp h1 2
  have hp3 : p^3≤1 := by simpa using pow_le_pow_left₀ hp h1 3
  have hs : 0<1-2*p := by linarith
  constructor
  · rw [he,show p-(p*(1-p)+(p*(1-p))^2+2*(p*(1-p))^3)=p^4*(5-6*p+2*p^2) by ring,
      abs_mul,abs_of_nonneg (pow_nonneg hp 4)]
    rw [mul_comm 8]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp 4)
    exact abs_le.mpr ⟨by nlinarith only [h1,sq_nonneg p],by nlinarith only [hp,hp2]⟩
  · have hid : pesoTorre p-(t+2*t^2+6*t^3) = p^4*(20-50*p+42*p^2-12*p^3)/(1-2*p) := by
      rw [he]
      unfold pesoTorre
      apply (eq_div_iff hs.ne').mpr
      rw [sub_mul,div_mul_cancel₀ _ hs.ne']
      ring
    rw [hid,abs_div,abs_mul,abs_of_pos hs,abs_of_nonneg (pow_nonneg hp 4)]
    apply (div_le_iff₀ hs).mpr
    have hc : |20-50*p+42*p^2-12*p^3|≤124 :=
      abs_le.mpr ⟨by nlinarith only [hp2,hp3,h1,sq_nonneg p],by nlinarith only [hp,hp2,pow_nonneg hp 3]⟩
    nlinarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg hp 4),
      mul_le_mul_of_nonneg_left hsmall (pow_nonneg hp 4)]

/-- Los tres desarrollos por casilla de A.9, paso 2, con resto absoluto en la cuarta potencia
de una cota común para el peso y el potencial [ap_delta.tex:40–48]. -/
theorem taylor_casilla_torre {x s p e : ℝ} (hx : 0≤x) (hx1 : x≤e) (hs : |s|≤e) (he : e≤1/32)
    (hp : 0≤p) (hsmall : p<1/2) (hstat : p*(1-p)=x*Real.exp s) :
    |p-x-x*s-(x*s^2/2+x^2+2*x^2*s+2*x^3)| ≤ 2065*e^4 ∧
    |pesoTorre p-x-(x*s+x*s^2/2+2*x^2+4*x^2*s+6*x^3)| ≤ 65000*e^4 ∧
    |omegaTorre p+(2/3)*x^3| ≤ 5500*e^4 := by
  let t := x*Real.exp s
  have he0 : 0≤e := hx.trans hx1
  have hExp : |Real.exp s-1|≤2*e := (Real.abs_exp_sub_one_le (hs.trans (by linarith))).trans (by linarith)
  have htx : t≤2*x := by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left (show Real.exp s≤2 by linarith [(abs_le.mp hExp).2]) hx]
  have hpx : p≤2*t := by
    change p≤2*(x*Real.exp s); rw [← hstat]; nlinarith [mul_nonneg hp (le_of_lt (sub_pos.mpr hsmall))]
  have hpe : p≤4*e := by linarith
  have hp4 : p≤1/4 := by linarith
  obtain ⟨ha,hb⟩ := expansions_rama_torre hp hp4 (show t=p*(1-p) from hstat.symm)
  have hp4e : p^4≤(4*e)^4 := pow_le_pow_left₀ hp hpe 4
  have hA : |t-(x+x*s+x*s^2/2)| ≤ e^4 := by
    rw [show t-(x+x*s+x*s^2/2)=x*(Real.exp s-(1+s+s^2/2)) by dsimp [t]; ring,abs_mul,abs_of_nonneg hx]
    apply (mul_le_mul hx1 ((exp_resto_tres (hs.trans (by linarith))).trans (pow_le_pow_left₀ (abs_nonneg _) hs 3))
      (abs_nonneg _) he0).trans_eq
    ring
  have hB : |t^2-(x^2+2*x^2*s)|≤4*e^4 := by
    have hxs : |2*s|≤2*e := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
    have hs2 : |Real.exp (2*s)-1-2*s|≤(2*e)^2 :=
      (Real.abs_exp_sub_one_sub_id_le (hxs.trans (by linarith))).trans (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxs 2)
    have ht2 : t^2=x^2*Real.exp (2*s) := by dsimp [t]; rw [mul_pow,two_mul,Real.exp_add,sq (Real.exp s)]
    rw [ht2,show x^2*Real.exp (2*s)-(x^2+2*x^2*s)=x^2*(Real.exp (2*s)-1-2*s) by ring,
      abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact (mul_le_mul (pow_le_pow_left₀ hx hx1 2) hs2 (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hC : |t^3-x^3|≤6*e^4 := by
    have hxs : |3*s|≤3*e := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]; linarith
    have hs3 : |Real.exp (3*s)-1|≤6*e := (Real.abs_exp_sub_one_le (hxs.trans (by linarith))).trans (by linarith)
    have ht3 : t^3=x^3*Real.exp (3*s) := by dsimp [t]; rw [mul_pow,show 3*s=s+s+s by ring,Real.exp_add,Real.exp_add]; ring
    rw [ht3,show x^3*Real.exp (3*s)-x^3=x^3*(Real.exp (3*s)-1) by ring,abs_mul,abs_of_nonneg (pow_nonneg hx 3)]
    exact (mul_le_mul (pow_le_pow_left₀ hx hx1 3) hs3 (abs_nonneg _) (pow_nonneg he0 3)).trans_eq (by ring)
  have hdt : |t-x|≤2*e^2 := by
    rw [show t-x=x*(Real.exp s-1) by dsimp [t]; ring,abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul hx1 hExp (abs_nonneg _) he0).trans_eq (by ring)
  have hdiff : |p-x|≤18*e^2 := by
    rw [show p-x=p^2+(t-x) by change p-x=p^2+(x*Real.exp s-x); nlinarith only [hstat]]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hdt,pow_le_pow_left₀ hp hpe 2]
  have hcube : |p^3-x^3|≤378*e^4 := by
    rw [show p^3-x^3=(p-x)*(p^2+p*x+x^2) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤p^2+p*x+x^2)]
    have hf : p^2+p*x+x^2≤21*e^2 := by
      nlinarith only [pow_le_pow_left₀ hp hpe 2,pow_le_pow_left₀ hx hx1 2,
        mul_le_mul hpe hx1 hx (by positivity)]
    exact (mul_le_mul hdiff hf (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨?_,?_,?_⟩
  · apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hA).1,
      (abs_le.mp hA).2,(abs_le.mp hB).1,(abs_le.mp hB).2,(abs_le.mp hC).1,(abs_le.mp hC).2,hp4e]
  · apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hA).1,
      (abs_le.mp hA).2,(abs_le.mp hB).1,(abs_le.mp hB).2,(abs_le.mp hC).1,(abs_le.mp hC).2,hp4e,pow_nonneg he0 4]
  · have ho := omega_resto hp hp4
    apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp ho).1,(abs_le.mp ho).2,
      (abs_le.mp hcube).1,(abs_le.mp hcube).2,hp4e,pow_nonneg he0 4]

end Erdos725.Articulo1

