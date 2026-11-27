import Erdos725Articulo1.RaizEspectral
import Erdos725Articulo1.RegularidadEstatica

open Finset Matrix

namespace Erdos725.Articulo1

private theorem cota_factor_inverso {u t : ℝ} (hu : 0≤u) (hut : u≤t) (ht : t<1) :
    (1-u)⁻¹ ≤ Real.exp (u/(1-t)) := by
  have hs : 0<1-u := by linarith
  have hh : (1-u)⁻¹=1+u/(1-u) := by field_simp; ring
  rw [hh]
  exact (Real.add_one_le_exp _ |> le_trans (le_of_eq (add_comm _ _))).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hu (by linarith) (by linarith)))

/-- Majoración uniforme de la inversa de la raíz normalizada en el disco interior. -/
theorem inversa_raiz_acotada {K : ℕ} (σ : Fin K → ℝ) {z : ℂ} {θ : ℝ} (hθ : θ<1)
    (h : ∀ i, ‖z‖^2*(σ i)^2≤θ) :
    raizEspectral σ z ≠ 0 ∧ ‖(raizEspectral σ z)⁻¹‖ ≤ Real.exp (‖z‖^2*(∑ i, (σ i)^2)/(1-θ)) := by
  let u (i : Fin K) := ‖z‖^2*(σ i)^2
  have hu (i) : 0≤u i := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he (i) : ‖z^2*(σ i:ℂ)^2‖ = u i := by simp [u,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hl (i) : 1-u i ≤ ‖1-z^2*(σ i:ℂ)^2‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (z^2*(σ i:ℂ)^2)
    simpa [he] using hh
  have hs (i) : 0<1-u i := by have hi:=h i; change u i≤θ at hi; linarith
  have hn (i) : 1-z^2*(σ i:ℂ)^2 ≠ 0 := norm_pos_iff.mp ((hs i).trans_le (hl i))
  have hp (i) : 0<Real.sqrt ‖1-z^2*(σ i:ℂ)^2‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr (hn i))
  have hi (i) : (Real.sqrt ‖1-z^2*(σ i:ℂ)^2‖)⁻¹ ≤ Real.exp (u i/(1-θ)) := by
    have hlow : 1-u i ≤ Real.sqrt ‖1-z^2*(σ i:ℂ)^2‖ := by
      apply Real.le_sqrt_of_sq_le
      apply le_trans _ (hl i)
      nlinarith only [mul_nonneg (hu i) (hs i).le]
    exact (inv_anti₀ (hs i) hlow).trans (cota_factor_inverso (hu i) (h i) hθ)
  have hnorm (i) : ‖(1-z^2*(σ i:ℂ)^2)^((1/2:ℝ):ℂ)‖=Real.sqrt ‖1-z^2*(σ i:ℂ)^2‖ := by
    rw [Complex.norm_cpow_real,← Real.sqrt_eq_rpow]
  constructor
  · exact prod_ne_zero_iff.mpr (fun i _ => norm_pos_iff.mp ((hnorm i).symm ▸ hp i))
  · rw [norm_inv,raizEspectral,norm_prod,← prod_inv_distrib,mul_sum,sum_div,Real.exp_sum]
    simp_rw [hnorm]
    exact prod_le_prod (fun i _ => (inv_pos.mpr (hp i)).le) (fun i _ => hi i)

end Erdos725.Articulo1
