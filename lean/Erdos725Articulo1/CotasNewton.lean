import Erdos725Articulo1.NormaNewtonTorre
import Erdos725Articulo1.EcuacionTorre

open Finset Set
namespace Erdos725.Articulo1

noncomputable def pendienteNewton (p s : ℝ) := p*Real.exp s/Real.sqrt (1-4*(p*Real.exp s))

private theorem exp_octavo : Real.exp (1/8)≤17/15 := by
  have h := Real.exp_bound (x:=(1/8:ℝ)) (by norm_num) (by norm_num : 0<(4:ℕ))
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith [(abs_le.mp h).2]

private theorem limites_exp_peso {p s : ℝ} (hp : 0≤p) (hpe : p≤1/119) (hs : |s|≤1/8) :
    15/17≤Real.exp s ∧ Real.exp s≤17/15 ∧ 0≤p*Real.exp s ∧ p*Real.exp s≤1/100 ∧
    98/100≤Real.sqrt (1-4*(p*Real.exp s)) ∧ Real.sqrt (1-4*(p*Real.exp s))≤1 := by
  have he := (Real.exp_le_exp.mpr (abs_le.mp hs).2).trans exp_octavo
  have he' := (Real.exp_le_exp.mpr (show -s≤1/8 by linarith [(abs_le.mp hs).1])).trans exp_octavo
  rw [Real.exp_neg] at he'
  have hpos := Real.exp_pos s
  have hl : 15/17≤Real.exp s := by
    rw [inv_eq_one_div,div_le_iff₀ hpos] at he'; linarith
  have ht := mul_nonneg hp hpos.le
  have hsmall := mul_le_mul hpe he hpos.le (by norm_num : 0≤(1/119:ℝ))
  have hsq := Real.sq_sqrt (show 0≤1-4*(p*Real.exp s) by linarith)
  have hnn := Real.sqrt_nonneg (1-4*(p*Real.exp s))
  refine ⟨hl,he,ht,by linarith,?_,?_⟩
  · by_contra! h; nlinarith only [hsq,hsmall,mul_pos (sub_pos.mpr h) (show 0<98/100+Real.sqrt (1-4*(p*Real.exp s)) by positivity)]
  · by_contra! h; nlinarith only [hsq,ht,mul_pos (sub_pos.mpr h) (show 0<1+Real.sqrt (1-4*(p*Real.exp s)) by positivity)]

private theorem base_newton {p s : ℝ} (hp : 0≤p) (hpe : p≤1/119) (hs : |s|≤1/8) :
    raizTorre (p*Real.exp s)≤(100/99)*(p*Real.exp s) := by
  obtain ⟨_,_,ht,hu,hr,_⟩ := limites_exp_peso hp hpe hs
  have ha := Real.sq_sqrt (show 0≤1-4*(p*Real.exp s) by linarith)
  have hb : raizTorre (p*Real.exp s)*(1+Real.sqrt (1-4*(p*Real.exp s)))=2*(p*Real.exp s) := by
    unfold raizTorre; nlinarith only [ha]
  have hpos := (raiz_torre_datos ht (by linarith : p*Real.exp s≤1/16)).1
  nlinarith only [hb,mul_nonneg hpos (sub_nonneg.mpr hr)]

theorem cotas_newton_raiz {p s : ℝ} (hp : 0≤p) (hpe : p≤1/119) (hs : |s|≤1/8) :
    raizTorre (p*Real.exp s)≤(3/2)*p ∧ pendienteNewton p s≤(116/100)*p ∧
    (88/100)*p≤pendienteNewton p s := by
  obtain ⟨hl,he,_,_,hr,hr'⟩ := limites_exp_peso hp hpe hs
  have hr0 : 0<Real.sqrt (1-4*(p*Real.exp s)) := by linarith
  refine ⟨?_,(div_le_iff₀ hr0).mpr ?_,(le_div_iff₀ hr0).mpr ?_⟩
  · nlinarith only [base_newton hp hpe hs,mul_le_mul_of_nonneg_left he hp,hp]
  · nlinarith only [mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left hr hp,hp]
  · nlinarith only [mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hr' hp,hp]

theorem pesos_centro_newton {p : ℝ} (hp : 0≤p) (hpe : p≤1/119) :
    |raizTorre p-p|≤(103/100)*p^2 ∧ p≤pendienteNewton p 0 ∧ pendienteNewton p 0≤(102/100)*p := by
  have hh := base_newton hp hpe (s:=0) (by norm_num)
  simp only [Real.exp_zero,mul_one] at hh
  obtain ⟨hn,_,he,_,_⟩ := raiz_torre_datos hp (show p≤1/16 by linarith)
  have ha := Real.sq_sqrt (show 0≤1-4*p by linarith)
  have hr := Real.sqrt_nonneg (1-4*p)
  have hl : (100/102:ℝ)≤Real.sqrt (1-4*p) := by
    by_contra! h; nlinarith only [ha,hpe,mul_pos (sub_pos.mpr h) (show 0<100/102+Real.sqrt (1-4*p) by positivity)]
  have hu : Real.sqrt (1-4*p)≤1 := by
    by_contra! h; nlinarith only [hp,ha,mul_pos (sub_pos.mpr h) (show 0<1+Real.sqrt (1-4*p) by positivity)]
  have hpos : 0<Real.sqrt (1-4*p) := by linarith
  rw [show raizTorre p-p=(raizTorre p)^2 by nlinarith only [he],abs_of_nonneg (sq_nonneg _)]
  simp only [pendienteNewton,Real.exp_zero,mul_one]
  refine ⟨?_,(le_div_iff₀ hpos).mpr ?_,(div_le_iff₀ hpos).mpr ?_⟩
  · nlinarith only [pow_le_pow_left₀ hn hh 2,sq_nonneg p]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hp
  · nlinarith only [mul_le_mul_of_nonneg_left hl hp]

theorem derivada_peso_newton {p s : ℝ} (hp : 0≤p) (hpe : p≤1/119) (hs : |s|≤1/8) :
    HasDerivAt (fun u => raizTorre (p*Real.exp u)) (pendienteNewton p s) s := by
  obtain ⟨_,_,_,ht,_,_⟩ := limites_exp_peso hp hpe hs
  convert (derivada_raiz_torre (show p*Real.exp s<1/4 by linarith)).comp s ((Real.hasDerivAt_exp s).const_mul p) using 1
  unfold pendienteNewton; ring

private theorem derivada_pendiente {p s : ℝ} (hp : 0≤p) (hpe : p≤1/119) (hs : |s|≤1/8) :
    ∃ w : ℝ, HasDerivAt (pendienteNewton p) w s ∧ |w|≤(5/4)*p := by
  let t := p*Real.exp s
  let a := Real.sqrt (1-4*t)
  obtain ⟨_,_,ht,ht',ha,_⟩ := limites_exp_peso hp hpe hs
  change 98/100 ≤ a at ha
  have ha0 : 0<a := by linarith
  have hd := (Real.hasDerivAt_exp s).const_mul p
  have hsq := Real.sq_sqrt (show 0<1-4*t by dsimp [t]; linarith).le
  have hsqrt := ((hd.const_mul 4).const_sub 1).sqrt (show 1-4*t≠0 by dsimp [t]; linarith)
  have hh := hd.div hsqrt ha0.ne'
  refine ⟨pendienteNewton p s*(1+2*t/(1-4*t)),?_,?_⟩
  · convert hh using 1
    change t/a*(1+2*t/(1-4*t))=(t*a-t*((-(4*t))/(2*a)))/a^2
    change a^2=1-4*t at hsq
    rw [← hsq]; field_simp; ring
  · change 0≤t at ht
    change t≤1/100 at ht'
    have hpos : 0<1-4*t := by linarith
    have hu : 2*t/(1-4*t)≤1/40 := (div_le_iff₀ hpos).mpr (by linarith)
    have hp0 : 0≤pendienteNewton p s := div_nonneg ht ha0.le
    rw [abs_of_nonneg (mul_nonneg hp0 (by positivity))]
    nlinarith only [mul_le_mul_of_nonneg_left hu hp0,(cotas_newton_raiz hp hpe hs).2.1,hp]

theorem lipschitz_pendiente_newton {p s t : ℝ} (hp : 0≤p) (hpe : p≤1/119)
    (hs : |s|≤1/8) (ht : |t|≤1/8) : |pendienteNewton p s-pendienteNewton p t| ≤ (5/4)*p*|s-t| := by
  have hd (u : ℝ) (hu : u∈Set.Icc (-(1/8)) (1/8)) : HasDerivAt (pendienteNewton p) (deriv (pendienteNewton p) u) u :=
    ((derivada_pendiente hp hpe (abs_le.mpr hu)).choose_spec.1).differentiableAt.hasDerivAt
  have hh := (convex_Icc (-(1/8:ℝ)) (1/8)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => by
      obtain ⟨v,hv,hb⟩ := derivada_pendiente hp hpe (abs_le.mpr hu)
      simpa only [Real.norm_eq_abs,hv.deriv] using hb) (abs_le.mp ht) (abs_le.mp hs)
  exact hh

theorem resto_diferencias_newton {p s t R : ℝ} (hp : 0≤p) (hpe : p≤1/119)
    (hs : |s|≤R) (ht : |t|≤R) (hR : R≤1/8) :
    |(raizTorre (p*Real.exp s)-pendienteNewton p 0*s)-(raizTorre (p*Real.exp t)-pendienteNewton p 0*t)|≤
    (5/4)*p*R*|s-t| := by
  let f := fun x => raizTorre (p*Real.exp x)-pendienteNewton p 0*x
  have hd (u : ℝ) (hu : u∈Set.Icc (-R) R) : HasDerivAt f (pendienteNewton p u-pendienteNewton p 0) u := by
    convert (derivada_peso_newton hp hpe ((abs_le.mpr hu).trans hR)).sub ((hasDerivAt_id u).const_mul (pendienteNewton p 0)) using 1
    simp
  have hh := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => by
      have h := lipschitz_pendiente_newton hp hpe ((abs_le.mpr hu).trans hR) (s:=u) (t:=0) (by norm_num)
      simpa only [Real.norm_eq_abs,sub_zero] using h.trans
        (mul_le_mul_of_nonneg_left (show |u-0|≤R by simpa using abs_le.mpr hu) (by positivity)))
    (abs_le.mp ht) (abs_le.mp hs)
  exact hh

theorem resto_cuadratico_newton {p s : ℝ} (hp : 0≤p) (hpe : p≤1/119) (hs : |s|≤1/8) :
    |raizTorre (p*Real.exp s)-raizTorre p-pendienteNewton p 0*s|≤(5/8)*p*s^2 := by
  let A := (5/4)*p
  let t := pendienteNewton p 0
  have help (e : ℝ) (he : |e|=1) : e*(raizTorre (p*Real.exp s)-raizTorre p-t*s)≤(A/2)*s^2 := by
    let F := fun v : ℝ => e*(raizTorre (p*Real.exp (v*s))-raizTorre p-t*(v*s))-(A/2)*s^2*v^2
    let V := fun v : ℝ => e*((pendienteNewton p (v*s)-t)*s)-A*s^2*v
    have hvs (v : ℝ) (hv : v∈Set.Icc (0:ℝ) 1) : |v*s|≤1/8 := by
      rw [abs_mul,abs_of_nonneg hv.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans hs
    have hd (v : ℝ) (hv : v∈Set.Icc (0:ℝ) 1) : HasDerivAt F (V v) v := by
      have hlin := (hasDerivAt_id v).mul_const s
      have hd1 := ((derivada_peso_newton hp hpe (hvs v hv)).comp v hlin).sub_const (raizTorre p)
      have hd2 := ((hd1.sub (hlin.const_mul t)).const_mul e).sub (((hasDerivAt_id v).pow 2).const_mul ((A/2)*s^2))
      convert hd2 using 1
      dsimp only [V,id_eq]; ring
    have hmono : AntitoneOn F (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun v hv => (hd v hv).continuousAt.continuousWithinAt
      · exact fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt
      · intro v hv
        have hv' : v∈Set.Icc (0:ℝ) 1 := interior_subset hv
        rw [(hd v hv').deriv]
        have hw := lipschitz_pendiente_newton hp hpe (hvs v hv') (t:=0) (by norm_num)
        simp only [sub_zero,abs_mul,abs_of_nonneg hv'.1] at hw
        have hterm : |e*((pendienteNewton p (v*s)-t)*s)|≤A*s^2*v := by
          rw [abs_mul,he,one_mul,abs_mul]
          exact (mul_le_mul_of_nonneg_right hw (abs_nonneg s)).trans_eq (by dsimp [A]; rw [mul_assoc,mul_assoc v,← sq,sq_abs]; ring)
        exact sub_nonpos.mpr ((le_abs_self _).trans hterm)
    have hh := hmono (show (0:ℝ)∈Set.Icc 0 1 by norm_num) (show (1:ℝ)∈Set.Icc 0 1 by norm_num) zero_le_one
    simpa [F,sub_nonpos] using hh
  have hh1 := help 1 (by norm_num)
  have hh2 := help (-1) (by norm_num)
  apply abs_le.mpr
  dsimp [A,t] at hh1 hh2
  constructor <;> linarith

end Erdos725.Articulo1
