import Erdos725Articulo1.SumaSublineal
import Erdos725Articulo1.AplicacionesLi

open Finset

namespace Erdos725.Articulo1

/-- Promedio exponencial con resto controlado en media [sublineal.tex:8-16]. -/
theorem log_media_exp_acotada {S : Type*} [Fintype S] (p a : S → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hmasa : ∑ x, p x = 1) (ha : ∀ x, |a x| ≤ 1/2) :
    |Real.log (∑ x, p x * Real.exp (a x))| ≤ 2 * ∑ x, p x * |a x| := by
  let e := ∑ x, p x * |a x|
  let q := ∑ x, p x * Real.exp (a x)
  have he : 0 ≤ e := sum_nonneg fun x _ => mul_nonneg (hp x) (abs_nonneg _)
  have he' : e ≤ 1/2 := calc
    _ ≤ ∑ x, p x * (1/2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha x) (hp x)
    _ = _ := by rw [← sum_mul, hmasa, one_mul]
  have hlo : 1-e ≤ q := calc
    _ = ∑ x, p x * (1-|a x|) := by simp only [mul_sub, mul_one, sum_sub_distrib, hmasa]; rfl
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a x), neg_abs_le (a x)]) (hp x)
  have hu (x : S) : Real.exp (a x) ≤ 1+2*|a x| := by
    apply (Real.exp_le_exp.mpr (le_abs_self _)).trans
    apply (Real.exp_bound_div_one_sub_of_interval (abs_nonneg _) (by linarith [ha x])).trans
    apply (div_le_iff₀ (by linarith [ha x])).mpr
    nlinarith [mul_nonneg (abs_nonneg (a x)) (show 0 ≤ 1-2*|a x| by linarith [ha x])]
  have hhi : q ≤ 1+2*e := calc
    _ ≤ ∑ x, p x*(1+2*|a x|) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hu x) (hp x)
    _ = _ := by
      simp only [mul_add, mul_one, sum_add_distrib, hmasa]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
  have hq : 0 < q := by linarith
  have hone : 1 ≤ (1+2*e)*q := calc
    _ ≤ (1+2*e)*(1-e) := by nlinarith [mul_nonneg he (show 0 ≤ 1-2*e by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hinv : q⁻¹ ≤ 1+2*e := by simpa only [one_div] using (div_le_iff₀ hq).mpr hone
  change |Real.log q| ≤ 2*e
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hq], by linarith [Real.log_le_sub_one_of_pos hq]⟩

end Erdos725.Articulo1
