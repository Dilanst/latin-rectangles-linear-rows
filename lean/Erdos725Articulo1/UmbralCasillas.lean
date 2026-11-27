import Erdos725Articulo1.CasillasFila

open Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.VarianzaFila

/-- Umbral común para aplicar 6.1 a todas las filas suprimidas [varianza.tex:35–50]. -/
theorem control_casillas_bueno (hC : HipCasillas) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ nV : ℕ, ∃ CU : ℝ, 0 ≤ CU ∧ ∀ n m : ℕ, nV ≤ n → (m:ℝ)+1 ≤ c*n →
    ∀ R : Rect (m+1) n, EsBueno c R.val → ∀ r, ControlCasillas (borrar r R) ((n:ℝ)-m) (CU/n) := by
  let r₀ := (2:ℝ)^(-(4:ℝ)⁻¹)
  have hr : r₀ < 1 := by dsimp [r₀]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r₀ := Real.rpow_nonneg (by norm_num) _
  have hu : 1 ≤ 1/(1-c) := (le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith)
  obtain ⟨N,D,h⟩ := hC (1/(1-c)) (1-r₀) hu (sub_pos.mpr hr) (by linarith)
  obtain ⟨N',hN'⟩ := exists_nat_ge (40/(1-c)^2)
  refine ⟨max N N', |D|, abs_nonneg _, ?_⟩
  intro n m hn hmc R hR r
  have ht : 40/(1-c)^2 ≤ n := hN'.trans (by exact_mod_cast ((le_max_right _ _).trans hn : N'≤n))
  have hn0 : 0 < (n:ℝ) := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le ht
  have hm : m < n := by
    have hlt : (m:ℝ) < n := by nlinarith [mul_pos (sub_pos.mpr hc) hn0]
    exact_mod_cast hlt
  let S := borrar r R
  have hlat : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  have hcl := clase_buena_quitar_fila hc ht hmc (mem_filter.mp R.property).2 hR r
  have hcast : ((n-m:ℕ):ℝ) = (n:ℝ)-m := Nat.cast_sub hm.le
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have hrel : (n:ℝ)/((n-m:ℕ):ℝ) ≤ 1/(1-c) := by
    rw [hcast, div_le_div_iff₀ hd (sub_pos.mpr hc)]
    linarith
  have hnorm : ‖(1/((n-m:ℕ):ℝ)) • matriz (Residual S)-U n‖ ≤ 1-(1-r₀) := by
    rw [hcast, sub_sub_cancel]
    exact hcl.2.1
  obtain ⟨ha,hb⟩ := h n (n-m) ((le_max_left _ _).trans hn) (Residual S)
    (residual_fila hlat) (residual_columna hlat) hrel hnorm
  have aux {q θ d : ℝ} (hd' : 0 < d) (hθ : |θ| ≤ D/n) (hq : q=(1+θ)/d) :
      |q-1/d| ≤ (|D|/n)/d := by
    rw [hq, ← sub_div, add_sub_cancel_left, abs_div,abs_of_pos hd']
    gcongr
    exact hθ.trans (div_le_div_of_nonneg_right (le_abs_self _) hn0.le)
  constructor
  · intro i v hiv
    obtain ⟨θ,hθ,eq⟩ := ha i v hiv
    rw [hcast] at eq
    exact aux hd hθ eq
  · intro i v j w hv hw hij hvw
    obtain ⟨θ,hθ,eq⟩ := hb i v j w hv hw hij hvw
    rw [hcast] at eq
    exact aux (sq_pos_of_pos hd) hθ eq

end Erdos725.Articulo1.VarianzaFila
