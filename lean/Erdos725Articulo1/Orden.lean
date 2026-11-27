import Erdos725Articulo1.Enunciados

namespace Erdos725.Articulo1

/-- Forma relativa de la segunda estimación del Teorema 1.2 [intro.tex:65-66]. -/
theorem teoremaS_imp_orden (h : TeoremaS) : TeoremaS_orden := by
  obtain ⟨n₀, C, hC⟩ := h
  refine ⟨n₀, 1 + 12 * |C|, ?_⟩
  intro n k hn hk hkn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let r := Real.log ((L k n : ℝ) / Atilde k n) + (k : ℝ) * (k - 1 : ℝ) / (12 * (n : ℝ)^2)
  let hpos := 12 * (n : ℝ)^2 / (k : ℝ)^2
  have hp : 0 < hpos := by dsimp [hpos]; positivity
  have hr : |r| ≤ |C| * ((k : ℝ) / (n : ℝ)^2 + (k : ℝ)^3 / (n : ℝ)^3) :=
    (hC n k hn hk hkn).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hscale : hpos * ((k : ℝ) / (n : ℝ)^2 + (k : ℝ)^3 / (n : ℝ)^3) =
      12 * (1 / (k : ℝ) + (k : ℝ) / n) := by
    dsimp [hpos]
    field_simp
  refine ⟨-(1 / (k : ℝ) + hpos * r), ?_, ?_⟩
  · rw [abs_neg]
    calc
      _ ≤ |1 / (k : ℝ)| + |hpos * r| := abs_add_le _ _
      _ = 1 / (k : ℝ) + hpos * |r| := by rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ)),
        abs_mul, abs_of_pos hp]
      _ ≤ 1 / (k : ℝ) + hpos * (|C| * ((k : ℝ) / (n : ℝ)^2 + (k : ℝ)^3 / (n : ℝ)^3)) :=
        by gcongr
      _ ≤ _ := by rw [mul_left_comm hpos, hscale]; nlinarith [show 0 ≤ (k : ℝ) / n by positivity]
  · dsimp [hpos, r]
    field_simp
    ring

end Erdos725.Articulo1
