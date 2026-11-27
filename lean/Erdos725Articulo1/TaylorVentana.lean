import Erdos725Articulo1.InterpolanteCauchy

open Finset Metric

namespace Erdos725.Articulo1

noncomputable def coefEnUno (F : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k F 1 / k.factorial

/-- Taylor alrededor de uno, con resto uniforme de cualquier orden en el radio mitad. -/
theorem resto_ventana_cauchy (F : ℂ → ℂ) {r A : ℝ} (hr : 0<r) (hA : 0≤A)
    (hd : DifferentiableOn ℂ F (closedBall 1 r)) (hb : ∀ z ∈ sphere (1:ℂ) r, ‖F z‖≤A) :
    (∀ i, ‖coefEnUno F i‖ ≤ A/r^i) ∧
    ∀ (u : ℂ) (N : ℕ), ‖u‖≤r/2 →
      ‖F (1+u) - ∑ i ∈ range N, coefEnUno F i * u^i‖ ≤ (2*A/r^N)*‖u‖^N := by
  have hf : DiffContOnCl ℂ F (ball 1 r) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ hr.ne']
  have hc (i) : ‖coefEnUno F i‖ ≤ A/r^i := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr hf hb
    rw [coefEnUno,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (show 0<(i.factorial:ℝ) by positivity)).mpr
    exact h.trans_eq (by ring)
  refine ⟨hc,?_⟩
  intro u N hu
  have hin : 1+u ∈ ball (1:ℂ) r := by rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; linarith
  have hs : HasSum (fun i => coefEnUno F i*u^i) (F (1+u)) := by
    convert Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hin using 1
    ext i
    simp [coefEnUno,div_eq_mul_inv,mul_comm,mul_left_comm]
  let q := ‖u‖/r
  have hq0 : 0≤q := div_nonneg (norm_nonneg _) hr.le
  have hq1 : q≤1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hq : q<1 := by linarith
  have hg := summable_geometric_of_lt_one hq0 hq
  have hmaj (i : ℕ) : ‖coefEnUno F (i+N)*u^(i+N)‖ ≤ (A*q^N)*q^i := by
    rw [norm_mul,norm_pow]
    apply (mul_le_mul_of_nonneg_right (hc _) (by positivity)).trans_eq
    dsimp [q]
    rw [pow_add,pow_add]
    ring
  have hn := (hg.mul_left (A*q^N)).of_nonneg_of_le (fun i => norm_nonneg _) hmaj
  rw [← ((hasSum_nat_add_iff' N).mpr hs).tsum_eq]
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum hmaj (hg.mul_left _)).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq0 hq]
  have h2 : (1-q)⁻¹≤2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  calc
    _ ≤ (A*q^N)*2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA (pow_nonneg hq0 _))
    _ = _ := by dsimp [q]; ring

end Erdos725.Articulo1
