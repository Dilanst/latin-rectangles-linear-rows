import Erdos725Articulo1.Enunciados

open Filter

namespace Erdos725.Articulo1

/-- Una cola exponencial vence a la potencia en la contribución excepcional [teorema_a.tex:35–38]. -/
theorem cola_polinomio_exponencial {a : ℝ} (ha : 0 < a) (K p : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      K * (n:ℝ)^p * Real.exp (-a*n) ≤ 1/(n:ℝ)^2 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+2) a ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hK := (tendsto_const_nhds (x := K)).mul h
  have hev := hK.eventually_lt_const (show K*0 < 1 by ring_nf; norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 1,fun n hn => ?_⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := hN n (le_trans (le_max_left _ _) hn)
  change K*((n:ℝ)^(p+2) * Real.exp (-a*n)) < 1 at hh
  rw [Real.rpow_add hn0, Real.rpow_two] at hh
  apply (le_div_iff₀ (sq_pos_of_pos hn0)).mpr
  linarith only [hh]

end Erdos725.Articulo1
