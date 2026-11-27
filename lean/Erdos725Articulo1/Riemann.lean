import Erdos725Articulo1.Enunciados

open Finset Set Filter Topology

namespace Erdos725.Articulo1

private theorem psi_racional (x : ℝ) : psi x = (2*x^2-x)/(6*(1-x)^2) := by
  by_cases h : 1-x=0
  · simp [psi, f0, gg, h]
  · unfold psi f0 gg
    field_simp
    ring

/-- La fórmula cerrada φ tiene derivada ψ en todo el intervalo físico. -/
theorem derivada_phi {x : ℝ} (hx : x < 1) : HasDerivAt phi (psi x) x := by
  have hd : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hne := (sub_pos.mpr hx).ne'
  have h := (((((hd.inv hne).add ((hd.log hne).const_mul 3)).sub_const 1).add
    ((hasDerivAt_id x).const_mul 2)).div_const 6)
  convert h using 1
  · ext y
    simp [phi,one_div]
  · rw [psi_racional]
    field_simp
    ring

private theorem derivada_psi {x : ℝ} (hx : x < 1) :
    HasDerivAt psi ((3*x-1)/(6*(1-x)^3)) x := by
  have hd : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hne := (sub_pos.mpr hx).ne'
  have h := ((((hasDerivAt_pow 2 x).const_mul 2).sub (hasDerivAt_id x)).div
    ((hd.pow 2).const_mul 6) (by dsimp; positivity))
  convert h using 1
  · ext y
    exact psi_racional y
  · dsimp
    field_simp
    ring

theorem integral_psi {x : ℝ} (h0 : 0 ≤ x) (hx : x < 1) : ∫ t in 0..x, psi t = phi x := by
  have h (z : ℝ) (hz : z ∈ uIcc 0 x) := derivada_phi (lt_of_le_of_lt ((uIcc_of_le h0) ▸ hz).2 hx)
  have hs : ContinuousOn psi (uIcc 0 x) := fun z hz =>
    (derivada_psi (lt_of_le_of_lt ((uIcc_of_le h0) ▸ hz).2 hx)).continuousAt.continuousWithinAt
  simpa [phi] using intervalIntegral.integral_eq_sub_of_hasDerivAt h hs.intervalIntegrable

private theorem cotas_lipschitz_phi_psi (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 c, ∀ y ∈ Icc 0 c,
      |phi y-phi x| ≤ C*|y-x| ∧ |psi y-psi x| ≤ C*|y-x| := by
  let D := fun y : ℝ => (3*y-1)/(6*(1-y)^3)
  have hD : ContinuousOn D (Icc 0 c) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro y hy
    have hy' := sub_pos.mpr (hy.2.trans_lt hc)
    positivity
  have hs : ContinuousOn psi (Icc 0 c) := fun y hy =>
    (derivada_psi (hy.2.trans_lt hc)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  refine ⟨max B C, (norm_nonneg _).trans ((hB 0 ⟨le_rfl,hc0⟩).trans (le_max_left _ _)), ?_⟩
  intro x hx y hy
  constructor
  · exact (convex_Icc 0 c).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (derivada_phi (hu.2.trans_lt hc)).hasDerivWithinAt)
      (fun u hu => (hB u hu).trans (le_max_left _ _)) hx hy
  · exact (convex_Icc 0 c).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (derivada_psi (hu.2.trans_lt hc)).hasDerivWithinAt)
      (fun u hu => (hC u hu).trans (le_max_right _ _)) hx hy

/-- Error uniforme de la suma de Riemann en el Teorema 1.1. -/
theorem suma_psi_menos_phi (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ n → (k : ℝ) ≤ c*n →
      |(∑ i ∈ range k, psi ((i : ℝ)/n)) / n - phi ((k : ℝ)/n)| ≤ C*k/(n : ℝ)^2 := by
  obtain ⟨C,hC,hL⟩ := cotas_lipschitz_phi_psi c hc0 hc
  refine ⟨C,hC,?_⟩
  intro n k hn hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let u := fun i : ℕ => (i : ℝ)/n
  have hstep (i : ℕ) : u (i+1) - u i = 1/n := by dsimp [u]; push_cast; ring
  have hE (i : ℕ) (hi : i ∈ range k) :
      |psi (u i)/n - (phi (u (i+1))-phi (u i))| ≤ C/(n : ℝ)^2 := by
    have hik := mem_range.mp hi
    have hpos : 0 < u (i+1) - u i := by rw [hstep]; positivity
    have hu : 0 ≤ u i := div_nonneg (Nat.cast_nonneg _) hn0.le
    have hv : u (i+1) ≤ c := (div_le_iff₀ hn0).mpr ((by exact_mod_cast (show i+1 ≤ k by omega) : ((i+1:ℕ):ℝ) ≤ k).trans hk)
    have hcc : ContinuousOn phi (Icc (u i) (u (i+1))) := fun x hx =>
      (derivada_phi (hx.2.trans_lt (hv.trans_lt hc))).continuousAt.continuousWithinAt
    obtain ⟨w, hw, hphi⟩ := exists_hasDerivAt_eq_slope phi psi (sub_pos.mp hpos) hcc
      (fun x hx => derivada_phi (hx.2.trans_le hv |>.trans hc))
    have hphi' := (eq_div_iff hpos.ne').mp hphi
    have hL' := (hL (u i) ⟨hu, (sub_pos.mp hpos).le.trans hv⟩ w ⟨hu.trans hw.1.le,hw.2.le.trans hv⟩).2
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1.le)] at hL'
    have hw' : w-u i ≤ 1/n := by rw [← hstep i]; linarith [hw.2]
    have h := hL'.trans (mul_le_mul_of_nonneg_left hw' hC)
    rw [← hphi', hstep, show psi (u i)/n - psi w*(1/n) = -(psi w-psi (u i))/n by ring,
      abs_div, abs_neg, abs_of_pos hn0]
    exact (div_le_div_of_nonneg_right h hn0.le).trans_eq (by ring)
  have htel : (∑ i ∈ range k, (phi (u (i+1)) - phi (u i))) = phi (u k) := by
    induction k with
    | zero => simp [u,phi]
    | succ k ih =>
      rw [sum_range_succ, ih]
      · ring
      · have hle : (k : ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ k
        exact hle.trans hk
      · intro i hi
        exact hE i (mem_range.mpr (by have := mem_range.mp hi; omega))
  rw [sum_div, ← htel, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hE).trans_eq (by simp; ring))

/-- Las dos conclusiones del Teorema 1.1 se deducen de la estimación con la suma de ψ. -/
theorem teoremaA_de_suma_psi
    (h : ∀ c : ℝ, 0 < c → c < 1 → ∃ nA : ℕ, ∃ B : ℝ, ∀ n k : ℕ,
      nA ≤ n → 1 ≤ k → (k : ℝ) ≤ c*n →
      |Real.log ((L k n : ℝ)/Atilde k n) - (∑ i ∈ range k, psi ((i : ℝ)/n))/n| ≤
        B * k / (n : ℝ)^((3 : ℝ)/2)) : TeoremaA := by
  intro c hc hc1
  obtain ⟨nA,B,hB⟩ := h c hc hc1
  obtain ⟨D,hD,hR⟩ := suma_psi_menos_phi c hc.le hc1
  refine ⟨max nA 1,B+D,?_⟩
  intro n k hn hk hkc
  have h1 := hB n k ((le_max_left _ _).trans hn) hk hkc
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 := hR n k hn1 hkc
  have hr : (n : ℝ)^((3 : ℝ)/2) ≤ (n : ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have h3 := h2.trans (div_le_div_of_nonneg_left (mul_nonneg hD (Nat.cast_nonneg _))
    (Real.rpow_pos_of_pos hn0 _) hr)
  constructor
  · apply h1.trans
    gcongr
    linarith
  · have htri := abs_sub_le (Real.log ((L k n : ℝ)/Atilde k n))
      ((∑ i ∈ range k, psi ((i : ℝ)/n))/n) (phi ((k : ℝ)/n))
    exact htri.trans ((add_le_add h1 h3).trans_eq (by ring))

/-- Paso de la estimación logarítmica del Teorema 1.1 a k = ⌊cn⌋ y a la razón multiplicativa. -/
theorem teoremaA_suelo_de_teoremaA (hA : TeoremaA) : TeoremaA_suelo := by
  intro c hc hc1
  obtain ⟨nA,CA,h⟩ := hA c hc hc1
  obtain ⟨B,hB,hLip⟩ := cotas_lipschitz_phi_psi c hc.le hc1
  let D := |CA| + B
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) hB
  obtain ⟨nC,hnC⟩ := exists_nat_ge (1/c)
  obtain ⟨nD,hnD⟩ := exists_nat_ge (D^2)
  refine ⟨max (max nA nC) (max nD 2), 2*D, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hroot := Real.sqrt_pos.mpr hn0
  have hr1 : (1 : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by simpa using hn1)
  have hrn : Real.sqrt n ≤ n := by nlinarith only [Real.sq_sqrt hn0.le, mul_nonneg hroot.le (sub_nonneg.mpr hr1)]
  let k := ⌊c*n⌋₊
  have hk : (k : ℝ) ≤ c*n := Nat.floor_le (mul_nonneg hc.le hn0.le)
  have hk1 : 1 ≤ k := by
    apply Nat.le_floor
    have hcn : 1/c ≤ n := hnC.trans (by exact_mod_cast (show nC ≤ n by omega))
    have hh := (div_le_iff₀ hc).mp hcn
    push_cast
    linarith
  have hkn : k ≤ n := by exact_mod_cast hk.trans (by nlinarith only [mul_pos (sub_pos.mpr hc1) hn0] : c*n ≤ (n : ℝ))
  have hE := (h n k (by omega) hk1 hk).2
  have hfrac : (k : ℝ)/n ≤ c := (div_le_iff₀ hn0).mpr hk
  have hshift : |(k : ℝ)/n - c| ≤ 1/n := by
    rw [abs_of_nonpos (sub_nonpos.mpr hfrac)]
    have hf : c*n < (k : ℝ)+1 := Nat.lt_floor_add_one _
    apply (le_div_iff₀ hn0).mpr
    rw [neg_sub, sub_mul, div_mul_cancel₀ _ hn0.ne']
    linarith
  have hphi := (hLip c ⟨hc.le,le_rfl⟩ (k/n) ⟨div_nonneg (Nat.cast_nonneg _) hn0.le,hfrac⟩).1
  have hphi' : |phi ((k : ℝ)/n)-phi c| ≤ B/Real.sqrt n := by
    calc
      _ ≤ B*(1/n) := hphi.trans (mul_le_mul_of_nonneg_left hshift hB)
      _ ≤ B*(1/Real.sqrt n) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hroot hrn) hB
      _ = _ := by ring
  have hnPow : (n : ℝ)^((3 : ℝ)/2) = (n : ℝ)*Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, show (3:ℝ)/2=1+1/2 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  have hE' : |Real.log ((L k n : ℝ)/Atilde k n) - phi ((k : ℝ)/n)| ≤ |CA|/Real.sqrt n := by
    rw [hnPow] at hE
    calc
      _ ≤ _ := hE
      _ ≤ |CA| * n/(n*Real.sqrt n) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg hn0.le hroot.le)
        exact mul_le_mul (le_abs_self _) (by exact_mod_cast hkn) (Nat.cast_nonneg _) (abs_nonneg _)
      _ = _ := by field_simp
  let E := Real.log ((L k n : ℝ) / Atilde k n) - phi c
  have herr : |E| ≤ D/Real.sqrt n := by
    have htri := abs_sub_le (Real.log ((L k n : ℝ)/Atilde k n)) (phi ((k : ℝ)/n)) (phi c)
    exact htri.trans ((add_le_add hE' hphi').trans_eq (by dsimp [D]; ring))
  have hnD' : D^2 ≤ (n : ℝ) := hnD.trans (by exact_mod_cast (show nD ≤ n by omega))
  have hDs : D ≤ Real.sqrt n := (Real.le_sqrt hD hn0.le).mpr hnD'
  have he1 : |E| ≤ 1 := herr.trans ((div_le_one hroot).mpr hDs)
  have he := (Real.abs_exp_sub_one_le he1).trans (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
  have hpos : 0 < (L k n : ℝ)/Atilde k n := div_pos (by exact_mod_cast L_pos _ _ hkn) (Atilde_pos _ _ hkn hn2)
  have hexp : Real.exp E = (L k n : ℝ)/(Atilde k n * Real.exp (phi c)) := by
    rw [show E = _ from rfl, Real.exp_sub, Real.exp_log hpos, div_div]
  rw [hexp] at he
  exact he.trans_eq (by ring)

end Erdos725.Articulo1
