import Erdos725Articulo1.TaylorVentana

open Finset Filter Set Metric
open scoped Topology

namespace Erdos725.Articulo1

private theorem restriccion_primeras (F : ℂ → ℂ) {x : ℝ}
    (h : AnalyticAt ℂ F (x:ℂ)) :
    deriv (deriv (fun y : ℝ => (F y).re)) x = (iteratedDeriv 2 F x).re := by
  have he : deriv (fun y : ℝ => (F y).re) =ᶠ[𝓝 x] (fun y : ℝ => (deriv F y).re) := by
    have hg := h.eventually_analyticAt
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hg] with y hy
    exact hy.differentiableAt.hasDerivAt.real_of_complex.deriv
  rw [he.deriv_eq]
  simpa only [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using
    h.deriv.differentiableAt.hasDerivAt.real_of_complex.deriv

/-- Identificación del coeficiente cuadrático de una extensión holomorfa por su restricción real. -/
theorem segundo_coef_real (F : ℂ → ℂ) (h : AnalyticAt ℂ F 1) :
    (coefEnUno F 2).re = deriv (deriv (fun y : ℝ => (F y).re)) 1/2 := by
  have h' : AnalyticAt ℂ F ((1:ℝ):ℂ) := by simpa
  rw [restriccion_primeras _ h']
  norm_num [coefEnUno]

/-- Forma real del resto, incluso si se conservan sólo las partes reales de los coeficientes. -/
theorem resto_ventana_real (F : ℂ → ℂ) {r A : ℝ} (hr : 0<r) (hA : 0≤A)
    (hd : DifferentiableOn ℂ F (closedBall 1 r)) (hb : ∀ z ∈ sphere (1:ℂ) r, ‖F z‖≤A)
    (s : ℝ) (N : ℕ) (hs : |s-1|≤r/2) :
    |(F s).re - ∑ i ∈ range N, (coefEnUno F i).re * (s-1)^i| ≤ (2*A/r^N)*|s-1|^N := by
  let u := s-1
  have hn : ‖(u:ℂ)‖=|s-1| := (Complex.norm_real u).trans (Real.norm_eq_abs _)
  have h := (resto_ventana_cauchy F hr hA hd hb).2 (u:ℂ) N (hn ▸ hs)
  have he : (1:ℂ)+(u:ℂ)=(s:ℂ) := by dsimp [u]; push_cast; ring
  rw [he,hn] at h
  have hx := (Complex.abs_re_le_norm (F (s:ℂ)-∑ i ∈ range N, coefEnUno F i*(u:ℂ)^i)).trans h
  simpa only [Complex.sub_re,Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,u] using hx

end Erdos725.Articulo1
