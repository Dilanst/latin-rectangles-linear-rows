import Erdos725Articulo1.PuntoTorre

open Finset Matrix
open scoped NNReal

namespace Erdos725.Articulo1

/-- Rama pequeña de la ecuación u(1-u)=t [ap_punto.tex:26–35]. -/
noncomputable def raizTorre (t : ℝ) := (1-Real.sqrt (1-4*t))/2

theorem raiz_torre_datos {t : ℝ} (ht : 0≤t) (hs : t≤1/16) :
    0≤raizTorre t ∧ raizTorre t<1/2 ∧ raizTorre t*(1-raizTorre t)=t ∧
      raizTorre t≤2*t ∧ |raizTorre t-t|≤4*t^2 := by
  let a := Real.sqrt (1-4*t)
  have hpos : 0<a := Real.sqrt_pos.mpr (by linarith)
  have ha : a^2=1-4*t := Real.sq_sqrt (by linarith)
  have ha1 : a≤1 := by nlinarith [sq_nonneg (a-1)]
  have h1 : 0≤raizTorre t := by change 0≤(1-a)/2; linarith
  have h2 : raizTorre t<1/2 := by change (1-a)/2<1/2; linarith
  have he : raizTorre t*(1-raizTorre t)=t := by change (1-a)/2*(1-(1-a)/2)=t; nlinarith
  have hle : raizTorre t≤2*t := by nlinarith [mul_nonneg h1 (le_of_lt (sub_pos.mpr h2))]
  have hd : raizTorre t-t=(raizTorre t)^2 := by nlinarith only [he]
  refine ⟨h1,h2,he,hle,?_⟩
  rw [hd,abs_of_nonneg (sq_nonneg _)]
  nlinarith [pow_le_pow_left₀ h1 hle 2]

theorem derivada_raiz_torre {t : ℝ} (h : t<1/4) :
    HasDerivAt raizTorre (1/Real.sqrt (1-4*t)) t := by
  have hp : 0<1-4*t := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1-4*x) (-4) t := by
    convert (hasDerivAt_id t).const_mul 4 |>.const_sub 1 using 1
    simp
  have h2 := ((h1.sqrt hp.ne').const_sub 1).div_const 2
  convert h2 using 1
  field_simp
  norm_num

private theorem error_pendiente_torre {x s R ε : ℝ} (hx : 0≤x) (hε : x≤ε) (he : ε≤1/32)
    (hs : |s|≤R) (hR : R≤1/2) :
    |x*Real.exp s/Real.sqrt (1-4*(x*Real.exp s))-x| ≤ x*(2*R+32*ε) := by
  let t := x*Real.exp s
  have ht : 0≤t := mul_nonneg hx (Real.exp_pos _).le
  have he1 := Real.abs_exp_sub_one_le (hs.trans (by linarith))
  have hep : Real.exp s≤2 := by linarith [(abs_le.mp he1).2]
  have htx : t≤2*x := by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left hep hx]
  have ht2 : t≤1/16 := by linarith
  let a := Real.sqrt (1-4*t)
  have ha : a^2=1-4*t := Real.sq_sqrt (by linarith)
  have hap : 0<a := Real.sqrt_pos.mpr (by linarith)
  have ha1 : a≤1 := by nlinarith [sq_nonneg (a-1)]
  have ha0 : 1/2≤a := by nlinarith [mul_nonneg hap.le (show 0≤a by linarith)]
  have hl : 1-a≤4*t := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hap.le]
  have hprod : t/a-t ≤ 8*t^2 := by
    apply (sub_le_iff_le_add.mpr ((div_le_iff₀ hap).mpr ?_))
    nlinarith [mul_le_mul_of_nonneg_left hl ht,mul_le_mul_of_nonneg_left ha0 (sq_nonneg t)]
  have hlow : 0≤t/a-t := sub_nonneg.mpr ((le_div_iff₀ hap).mpr (by nlinarith [mul_le_mul_of_nonneg_left ha1 ht]))
  have hmod : |t-x|≤2*x*R := by
    rw [show t-x=x*(Real.exp s-1) by dsimp [t]; ring,abs_mul,abs_of_nonneg hx]
    nlinarith [mul_le_mul_of_nonneg_left he1 hx,mul_le_mul_of_nonneg_left hs hx]
  change |t/a-x|≤_
  rw [show t/a-x=(t/a-t)+(t-x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hlow]
  nlinarith [mul_le_mul htx (htx.trans (mul_le_mul_of_nonneg_left hε (by norm_num : 0≤(2:ℝ)))) ht (by positivity : 0≤2*x)]

/-- Lipschitz del resto de la ecuación estacionaria alrededor de las masas biestocásticas. -/
theorem resto_torre_lipschitz {x s t R ε : ℝ} (hx : 0≤x) (hε : x≤ε) (he : ε≤1/32)
    (hs : |s|≤R) (ht : |t|≤R) (hR : R≤1/2) :
    |(raizTorre (x*Real.exp s)-x*s)-(raizTorre (x*Real.exp t)-x*t)| ≤ x*(2*R+32*ε)*|s-t| := by
  let f (u : ℝ) := raizTorre (x*Real.exp u)-x*u
  have hd (u : ℝ) (hu : u∈Set.Icc (-R) R) : HasDerivAt f (x*Real.exp u/Real.sqrt (1-4*(x*Real.exp u))-x) u := by
    have hu' := abs_le.mpr hu
    have hh := Real.abs_exp_sub_one_le (hu'.trans (by linarith : R≤1))
    have hex : Real.exp u≤2 := by linarith [(abs_le.mp hh).2]
    have hsml : x*Real.exp u<1/4 := by nlinarith [mul_le_mul_of_nonneg_left hex hx]
    have h := ((derivada_raiz_torre hsml).comp u ((Real.hasDerivAt_exp u).const_mul x)).sub ((hasDerivAt_id u).const_mul x)
    convert h using 1
    ring
  have hh := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => by
      simpa only [Real.norm_eq_abs] using error_pendiente_torre hx hε he (abs_le.mpr hu) hR)
    (abs_le.mp ht) (abs_le.mp hs)
  simpa only [Real.norm_eq_abs] using hh

/-- Punto fijo bajo una contracción de razón 1/2 en la bola de radio 2d. -/
theorem cero_por_contraccion {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (F : E → E) {d : ℝ}
    (hd : 0≤d) (h0 : ‖F 0‖≤d)
    (hL : ∀ u w, ‖u‖≤2*d → ‖w‖≤2*d → ‖F u-F w‖≤(1/2:ℝ)*‖u-w‖) :
    ∃ u : E, ‖u‖≤2*d ∧ F u=u := by
  let s := Metric.closedBall (0:E) (2*d)
  have hmem (u : E) : u∈s ↔ ‖u‖≤2*d := by simp [s,Metric.mem_closedBall]
  have hz : (0:E)∈s := (hmem _).mpr (by simp; linarith)
  have hmaps : Set.MapsTo F s s := by
    intro u hu
    apply (hmem _).mpr
    have hdiff := hL u 0 ((hmem _).mp hu) ((hmem _).mp hz)
    rw [sub_zero] at hdiff
    have htri := norm_add_le (F u-F 0) (F 0)
    rw [sub_add_cancel] at htri
    linarith [(hmem _).mp hu]
  have hc : ContractingWith (1/2 : ℝ≥0) (hmaps.restrict F s s) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    change dist (F u) (F w) ≤ ((1/2:ℝ≥0):ℝ)*dist (u:E) w
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      hL u w ((hmem _).mp u.2) ((hmem _).mp w.2)
  obtain ⟨u,hu,hfix,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hc hz (edist_ne_top _ _)
  exact ⟨u,(hmem _).mp hu,hfix⟩

end Erdos725.Articulo1

