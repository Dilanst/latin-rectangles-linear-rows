import Erdos725Articulo1.NormaNewtonTorre

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem fijo_en_bola {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (F : E → E)
    {R q : ℝ} (hr : 0≤R) (hq : 0≤q) (hq1 : q<1) (hF : ∀ u, ‖u‖≤R → ‖F u‖≤R)
    (hL : ∀ u w, ‖u‖≤R → ‖w‖≤R → ‖F u-F w‖≤q*‖u-w‖) :
    ∃ u : E, ‖u‖≤R ∧ F u=u := by
  let s := Metric.closedBall (0:E) R
  have hm (u : E) : u∈s ↔ ‖u‖≤R := by simp [s,Metric.mem_closedBall]
  have hz : (0:E)∈s := (hm _).mpr (by simpa using hr)
  have hmaps : Set.MapsTo F s s := fun u hu => (hm _).mpr (hF _ ((hm _).mp hu))
  let q' : ℝ≥0 := ⟨q,hq⟩
  have hc : ContractingWith q' (hmaps.restrict F s s) := by
    refine ⟨hq1,LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    change dist (F u) (F w)≤q*dist (u:E) w
    simpa only [dist_eq_norm] using hL u w ((hm _).mp u.2) ((hm _).mp w.2)
  obtain ⟨u,hu,hfix,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hc hz (edist_ne_top _ _)
  exact ⟨u,(hm _).mp hu,hfix⟩

/-- Newton con derivada fijada en el centro: el resto cuadrático preserva la bola y la
cota de diferencias da una contracción estricta en el umbral de A.8. -/
theorem newton_radio_original {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (N : (ι→ℝ)→(ι→ℝ)) {H ε : ℝ} (hH : 0<H) (he : 0≤ε)
    (hsm : 11*H^2*ε≤1) (hdet : IsUnit J.det)
    (hInv : ∀y, ‖J⁻¹*ᵥy‖≤H*‖y‖)
    (hN : ∀u, ‖u‖≤(206/100)*H*ε → ‖N u‖≤(103/100)*ε+(5/2)*‖u‖^2)
    (hL : ∀u v, ‖u‖≤(206/100)*H*ε → ‖v‖≤(206/100)*H*ε →
      ‖N u-N v‖≤5*((206/100)*H*ε)*‖u-v‖) :
    ∃ z : ι→ℝ, ‖z‖≤(206/100)*H*ε ∧ J*ᵥz+N z=0 := by
  let R := (206/100)*H*ε
  let F := fun u => -(J⁻¹*ᵥN u)
  have hr : 0≤R := by dsimp [R]; positivity
  have hq : H*(5*R)<1 := by dsimp only [R]; nlinarith only [hsm,mul_nonneg (sq_nonneg H) he]
  have hmap (u) (hu : ‖u‖≤R) : ‖F u‖≤R := by
    change ‖-(J⁻¹*ᵥN u)‖≤R
    rw [norm_neg]
    apply (hInv _).trans ((mul_le_mul_of_nonneg_left (hN u hu) hH.le).trans _)
    have huv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (show 0≤H*(5/2:ℝ) by positivity)
    have hx := mul_le_mul_of_nonneg_right (le_of_lt hq) hr
    dsimp only [R] at *
    nlinarith only [huv,hx]
  have hdiff (u v) (hu : ‖u‖≤R) (hv : ‖v‖≤R) : ‖F u-F v‖≤(H*(5*R))*‖u-v‖ := by
    dsimp only [F]
    rw [neg_sub_neg,norm_sub_rev,← mulVec_sub]
    exact (hInv _).trans ((mul_le_mul_of_nonneg_left (hL _ _ hu hv) hH.le).trans_eq (by ring))
  obtain ⟨z,hz,hfix⟩ := fijo_en_bola F hr (by positivity) hq hmap hdiff
  refine ⟨z,hz,?_⟩
  conv_lhs => lhs; rw [← hfix]
  change J*ᵥ(-(J⁻¹*ᵥN z))+N z=0
  rw [mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ hdet,one_mulVec,neg_add_cancel]

noncomputable def restoLineaNewton {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (a : ℝ→ℝ) (z : ι→ℝ) (i : ι) :=
  ∑ j, (raizTorre (P i j*Real.exp (z i+z j))-P i j-a (P i j)*(z i+z j))

theorem cotas_resto_lineas {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (a : ℝ→ℝ)
    {R ε : ℝ} (hR : 0≤R) (he : 0≤ε) (hp : ∀i j, 0≤P i j) (hpe : ∀i j, P i j≤ε)
    (hrow : ∀i, ∑j,P i j=1)
    (hc : ∀x, 0≤x → x≤ε → |raizTorre x-x|≤(103/100)*x^2)
    (ht : ∀x u, 0≤x → x≤ε → |u|≤2*R →
      |raizTorre (x*Real.exp u)-raizTorre x-a x*u|≤(5/8)*x*u^2)
    (hL : ∀x u v, 0≤x → x≤ε → |u|≤2*R → |v|≤2*R →
      |(raizTorre (x*Real.exp u)-a x*u)-(raizTorre (x*Real.exp v)-a x*v)|≤(5/4)*x*(2*R)*|u-v|) :
    (∀z, ‖z‖≤R → ‖restoLineaNewton P a z‖≤(103/100)*ε+(5/2)*‖z‖^2) ∧
    (∀z y, ‖z‖≤R → ‖y‖≤R → ‖restoLineaNewton P a z-restoLineaNewton P a y‖≤5*R*‖z-y‖) := by
  have hab (u : ι→ℝ) (i j : ι) : |u i+u j|≤2*‖u‖ := (abs_add_le ..).trans (by
    linarith [show |u i|≤‖u‖ from norm_le_pi_norm u i,show |u j|≤‖u‖ from norm_le_pi_norm u j])
  constructor
  · intro z hz
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j, P i j*((103/100)*ε+(5/2)*‖z‖^2) := by
        apply sum_le_sum
        intro j _
        let x := P i j
        let u := z i+z j
        have hu : |u|≤2*R := (hab z i j).trans (by linarith)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (hab z i j) 2
        rw [sq_abs] at h2
        have htri := abs_add_le (raizTorre (x*Real.exp u)-raizTorre x-a x*u) (raizTorre x-x)
        rw [show (raizTorre (x*Real.exp u)-raizTorre x-a x*u)+(raizTorre x-x)=raizTorre (x*Real.exp u)-x-a x*u by ring] at htri
        apply htri.trans
        have hh := add_le_add (ht x u (hp i j) (hpe i j) hu) (hc x (hp i j) (hpe i j))
        apply hh.trans
        have hx : 0≤x := hp i j
        have hxε := mul_le_mul_of_nonneg_left (hpe i j) hx
        have hsu := mul_le_mul_of_nonneg_left h2 hx
        change _≤x*_
        dsimp only [u,x] at *
        nlinarith only [hxε,hsu]
      _ = _ := by rw [← sum_mul,hrow,one_mul]
  · intro z y hz hy
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |restoLineaNewton P a z i-restoLineaNewton P a y i| ≤ _
    unfold restoLineaNewton
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j, P i j*(5*R*‖z-y‖) := by
        apply sum_le_sum
        intro j _
        have hh := hL (P i j) (z i+z j) (y i+y j) (hp i j) (hpe i j) ((hab _ _ _).trans (by linarith)) ((hab _ _ _).trans (by linarith))
        rw [show (raizTorre (P i j*Real.exp (z i+z j))-P i j-a (P i j)*(z i+z j))-
              (raizTorre (P i j*Real.exp (y i+y j))-P i j-a (P i j)*(y i+y j)) =
              (raizTorre (P i j*Real.exp (z i+z j))-a (P i j)*(z i+z j))-
              (raizTorre (P i j*Real.exp (y i+y j))-a (P i j)*(y i+y j)) by ring]
        apply hh.trans
        have heq : z i+z j-(y i+y j)=(z-y) i+(z-y) j := by simp; ring
        rw [heq]
        exact (mul_le_mul_of_nonneg_left (hab (z-y) i j) (by positivity [hp i j])).trans_eq (by ring)
      _ = _ := by rw [← sum_mul,hrow,one_mul]

end Erdos725.Articulo1
