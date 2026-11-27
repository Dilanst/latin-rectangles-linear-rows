import Erdos725Articulo1.CauchyDiagramas

open Filter
open scoped Topology

namespace Erdos725.Articulo1.Diagramas

noncomputable def corteF3 (r c : ℝ) (K : ℕ) := ⌈((c+1)/Real.log r)*Real.sqrt K⌉₊

/-- Umbral uniforme para el corte del apéndice. Las dos colas auxiliares juntas
cuestan a lo sumo Λ³/K³. -/
theorem umbral_corte_F3 {r c d L P : ℝ} (hr : 1<r) (hc : 0≤c) (hL : 0<L) (hP : 0<P) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0≤K →
      let N := corteF3 r c K
      0<K ∧ 3≤N ∧ Real.exp 1*(N:ℝ)*(L/K) ≤ 1/2 ∧
        P*(Real.exp (c*Real.sqrt K+d)/r^N)+((L/K)/2)/r^N ≤ (L/K)^3 := by
  let κ := (c+1)/Real.log r
  have hlog : 0<Real.log r := Real.log_pos hr
  have hk : 0<κ := div_pos (by linarith) hlog
  let B := P*Real.exp d+L/2
  have hB : 0<B := by dsimp [B]; positivity
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).eventually_lt_const
    (show 0<L^3/B by positivity)
  obtain ⟨a,ha⟩ := eventually_atTop.mp hh
  let T := max (max 1 a) (max (3/κ) (2*Real.exp 1*L*(κ+1)))
  obtain ⟨K0,hK0⟩ := exists_nat_ge (T^2)
  refine ⟨K0,?_⟩
  intro K hK
  let x := Real.sqrt K
  let N := corteF3 r c K
  have hx0 : 0≤x := Real.sqrt_nonneg _
  have hx2 : x^2=(K:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hT : T≤x := Real.le_sqrt_of_sq_le (hK0.trans (by exact_mod_cast hK))
  have hx1 : 1≤x := (le_max_left 1 a).trans ((le_max_left _ _).trans hT)
  have hxa : a≤x := (le_max_right 1 a).trans ((le_max_left _ _).trans hT)
  have hx3 : 3/κ≤x := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hxL : 2*Real.exp 1*L*(κ+1)≤x := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hK1 : 1≤(K:ℝ) := by nlinarith only [hx2,hx1,sq_nonneg (x-1)]
  have hKN : 0<(K:ℝ) := by linarith
  have hNlo : κ*x≤N := Nat.le_ceil _
  have hNhi : (N:ℝ)≤(κ+1)*x := by
    have hu : (N:ℝ)<κ*x+1 := Nat.ceil_lt_add_one (mul_nonneg hk.le hx0)
    linarith
  have hN3 : 3≤N := by
    have h := (div_le_iff₀ hk).mp hx3
    exact_mod_cast (show (3:ℝ)≤N by linarith)
  refine ⟨by exact_mod_cast hKN,hN3,?_,?_⟩
  · change Real.exp 1*(N:ℝ)*(L/K) ≤ 1/2
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hKN).mpr
    have hu := mul_le_mul_of_nonneg_left hNhi (mul_nonneg (Real.exp_pos 1).le hL.le)
    have hv := mul_le_mul_of_nonneg_right hxL hx0
    nlinarith only [hu,hv,hx2]
  · have hr0 : 0<r := by linarith
    have hNlog : (c+1)*x ≤ (N:ℝ)*Real.log r := by
      have h := mul_le_mul_of_nonneg_right hNlo hlog.le
      apply le_trans _ h
      dsimp [κ]
      field_simp
      rfl
    have hpow : Real.exp ((c+1)*x) ≤ r^N := by
      rw [← Real.exp_log hr0,← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hNlog
    have hbig : Real.exp (c*x+d)/r^N ≤ Real.exp d*Real.exp (-x) := by
      apply (div_le_iff₀ (pow_pos hr0 _)).mpr
      apply le_trans _ (mul_le_mul_of_nonneg_left hpow (by positivity))
      rw [← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hsmall : (L/K/2)/r^N ≤ L/2*Real.exp (-x) := by
      apply (div_le_iff₀ (pow_pos hr0 _)).mpr
      have hcX : x≤(c+1)*x := by nlinarith only [mul_nonneg hc hx0]
      apply le_trans _ (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hcX).trans hpow) (by positivity))
      rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
      gcongr
      exact (div_le_self hL.le hK1)
    change P*(Real.exp (c*x+d)/r^N)+(L/K/2)/r^N ≤ _
    apply (add_le_add (mul_le_mul_of_nonneg_left hbig hP.le) hsmall).trans
    have htail := (lt_div_iff₀ hB).mp (ha x hxa)
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hKN 3)).mpr
    rw [← hx2]
    dsimp [B] at htail
    nlinarith only [htail.le]

end Erdos725.Articulo1.Diagramas
