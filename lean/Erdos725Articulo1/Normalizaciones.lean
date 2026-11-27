import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1

/-- Función α de la sección 10. -/
noncomputable def alpha (τ : ℝ) : ℝ :=
  1 / (2 * (1 - τ)) - 1 / (6 * (1 - τ) ^ 2) - 1 / 4

/-- Lema 10.1(d), válido para todo τ < 1. -/
theorem alpha_add_psi {τ : ℝ} (hτ : τ < 1) : alpha τ + psi τ = 1 / 12 := by
  unfold alpha psi f0 gg
  field_simp [ne_of_gt (sub_pos.mpr hτ)]
  ring

private theorem log_factorial_pos_arg (j : ℕ) : (0 : ℝ) < j.factorial := by
  exact_mod_cast Nat.factorial_pos j

/-- Suma de los logaritmos de los primeros j factores de un bloque de tamaño m. -/
private theorem suma_bloque (m j : ℕ) (hm : 0 < m) (hj : j ≤ m) :
    (∑ r ∈ range j, Real.log (1 - (r : ℝ) / m)) =
      Real.log (m.factorial : ℝ) - Real.log ((m - j).factorial : ℝ) - j * Real.log m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j < m := by omega
    have hdelta : 0 < m - j := by omega
    have hd : (0 : ℝ) < (m - j : ℕ) := by exact_mod_cast hdelta
    have hstep : m - j = (m - (j + 1)) + 1 := by omega
    have hfac : (m - j).factorial = (m - j) * (m - (j + 1)).factorial := by
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep]
    have hlog : Real.log ((m - j).factorial : ℝ) =
        Real.log ((m - j : ℕ) : ℝ) + Real.log ((m - (j + 1)).factorial : ℝ) := by
      rw [hfac, Nat.cast_mul, Real.log_mul hd.ne' (log_factorial_pos_arg _).ne']
    have hquot : 1 - (j : ℝ) / m = ((m - j : ℕ) : ℝ) / m := by
      rw [Nat.cast_sub hjm.le, sub_div, div_self hm'.ne']
    rw [sum_range_succ, ih hjm.le, hlog, hquot, Real.log_div hd.ne' hm'.ne', Nat.cast_succ]
    ring

private theorem suma_bloques (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    (∑ i ∈ range k, ∑ r ∈ range n, Real.log (1 - (r : ℝ) / (n * ((n : ℝ) - i)))) =
      Real.log ((n ^ 2).factorial : ℝ) - Real.log (((n - k) * n).factorial : ℝ) -
        n * Real.log (n.descFactorial k : ℝ) - k * n * Real.log n := by
  induction k with
  | zero => simp [pow_two]
  | succ k ih =>
    have hkn : k < n := by omega
    have hpn : 0 < n := by omega
    have hdiff : 0 < n - k := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpn
    have hd' : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast hdiff
    have hf' : (0 : ℝ) < n.descFactorial k := by
      exact_mod_cast Nat.descFactorial_pos.mpr hkn.le
    have hstep : n - k = (n - (k + 1)) + 1 := by omega
    have hsize : n ≤ (n - k) * n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ n - k by omega)
    have hrem : (n - k) * n - n = (n - (k + 1)) * n := by
      conv_lhs => rw [hstep, Nat.add_mul, one_mul]
      omega
    have harg : n * ((n : ℝ) - k) = (((n - k) * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hkn.le, mul_comm]
    have hlog : Real.log (n.descFactorial (k + 1) : ℝ) =
        Real.log ((n - k : ℕ) : ℝ) + Real.log (n.descFactorial k : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Real.log_mul hd'.ne' hf'.ne']
    rw [sum_range_succ, ih hkn.le, harg,
      suma_bloque _ _ (Nat.mul_pos hdiff hpn) hsize, hrem, Nat.cast_mul,
      Real.log_mul hd'.ne' hn'.ne', hlog, Nat.cast_succ]
    ring

/-- Identidad exacta del lema 10.1(a), también válida para k = 0 y para k = n. -/
theorem log_Atilde_div_Rprima (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    Real.log (Atilde k n / Rprima k n) =
      (∑ i ∈ range k, ∑ r ∈ range n, Real.log (1 - (r : ℝ) / (n * ((n : ℝ) - i)))) +
        (n * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) - k) / 2 -
          k * ((n : ℝ) - 1) / 2 * Real.log (1 - 1 / (n : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpos : (0 : ℝ) < n := by linarith
  have hbase : (0 : ℝ) < 1 - 1 / (n : ℝ) := sub_pos.mpr ((div_lt_one hpos).mpr hn')
  have hdesc : (0 : ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.mpr hk
  have hf := log_factorial_pos_arg n
  have hm := log_factorial_pos_arg ((n - k) * n)
  have hq := log_factorial_pos_arg (n ^ 2)
  rw [Real.log_div (Atilde_pos k n hk hn).ne' (Rprima_pos k n hk hn).ne', suma_bloques n k hn hk]
  unfold Atilde Rprima
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hdesc.ne' (by positivity), Real.log_pow]
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hbase _).ne',
    Real.log_rpow hbase, Real.log_div (by positivity) hq.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hm.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

end Erdos725.Articulo1
