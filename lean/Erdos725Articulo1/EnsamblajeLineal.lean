import Erdos725Articulo1.Riemann
import Erdos725Articulo1.Sublineal

open Finset

namespace Erdos725.Articulo1

/-- De la estimación de una fila a la suma y al suelo entero [teorema_a.tex:47–53]. -/
theorem teoremaA_de_fila
    (h : ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ, ∃ D : ℝ, ∀ n m : ℕ, N ≤ n → (m:ℝ) ≤ c*n →
      |Real.log (mediaLat m n (fun σ => Real.exp (Yfila σ))) - psi ((m:ℝ)/n)/n|
        ≤ D/(n:ℝ)^((3:ℝ)/2)) : TeoremaA ∧ TeoremaA_suelo := by
  have hA : TeoremaA := by
    apply teoremaA_de_suma_psi
    intro c hc hc1
    obtain ⟨N,D,hD⟩ := h c hc hc1
    refine ⟨max N 2, D, ?_⟩
    intro n k hn _ hk
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn : k ≤ n := by exact_mod_cast hk.trans (by nlinarith [mul_pos (sub_pos.mpr hc1) hn0] : c*n≤(n:ℝ))
    rw [log_L_div_Atilde_eq_suma_log_media _ _ hn2 hkn,sum_div,← sum_sub_distrib]
    calc
      _ ≤ _ := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range k, D/(n:ℝ)^((3:ℝ)/2) := by
        apply sum_le_sum
        intro m hm
        apply hD _ _ ((le_max_left _ _).trans hn)
        exact le_trans (by exact_mod_cast (mem_range.mp hm).le : (m:ℝ)≤k) hk
      _ = _ := by simp; ring
  exact ⟨hA,teoremaA_suelo_de_teoremaA hA⟩

end Erdos725.Articulo1
