import Erdos725Articulo1.Fibras
import Erdos725Articulo1.Orden

open Finset

namespace Erdos725.Articulo1

/-- Estimación escalar para la suma de f₀ [sublineal.tex:17-21]. -/
theorem error_f0 {t : ℝ} (_h0 : 0 ≤ t) (h1 : t ≤ 1/4) : |f0 t + t/6| ≤ t^2 := by
  have hd : 0 < 1-t := by linarith
  have ht3 : 0 ≤ 3-t := by linarith
  have he : f0 t + t/6 = -(t^2*((3-t)/(6*(1-t)^2))) := by unfold f0; field_simp; ring
  rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t^2*((3-t)/(6*(1-t)^2)))]
  apply (mul_le_of_le_one_right (sq_nonneg t))
  apply (div_le_one (by positivity)).mpr
  nlinarith [sq_nonneg t]

private theorem suma_indices (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) = (k : ℝ)*(k-1 : ℝ)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem suma_residuos {k n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn : 0 < (n : ℝ))
    (f : ℕ → ℝ) (h : ∀ i ∈ range k, |f i| ≤ C * ((i : ℝ)^2/(n : ℝ)^3 + 1/(n : ℝ)^2)) :
    |∑ i ∈ range k, f i| ≤ C * ((k : ℝ)/(n : ℝ)^2 + (k : ℝ)^3/(n : ℝ)^3) := calc
  _ ≤ ∑ i ∈ range k, |f i| := abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i ∈ range k, C*((k : ℝ)^2/(n : ℝ)^3 + 1/(n : ℝ)^2) := by
    apply sum_le_sum
    intro i hi
    apply (h i hi).trans
    have hik : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
    gcongr
  _ = _ := by simp; ring

theorem error_PhiN {n k : ℕ} (hn : 0 < n) (hk : 4*k ≤ n) :
    |PhiN n k + (k : ℝ)*(k-1 : ℝ)/(12*(n : ℝ)^2)| ≤ (k : ℝ)^3/(n : ℝ)^3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (∑ i ∈ range k, ((i : ℝ)/n/6)/n) = (k : ℝ)*(k-1 : ℝ)/(12*(n : ℝ)^2) := by
    rw [← sum_div, ← sum_div, ← sum_div, suma_indices]
    ring
  rw [← hl, PhiN, sum_div, ← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ range k, |f0 ((i : ℝ)/n)/n + (i/n/6)/n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, (k : ℝ)^2/(n : ℝ)^3 := by
      apply sum_le_sum
      intro i hi
      have hik : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
      have hi4 : (i : ℝ)/n ≤ 1/4 := by
        apply (div_le_iff₀ hn').mpr
        have h' : (4:ℝ)*k ≤ n := by exact_mod_cast hk
        linarith
      rw [← add_div, abs_div, abs_of_pos hn']
      calc
        _ ≤ ((i : ℝ)/n)^2/n := by gcongr; exact error_f0 (by positivity) hi4
        _ = (i : ℝ)^2/(n : ℝ)^3 := by ring
        _ ≤ _ := by gcongr
    _ = _ := by simp; ring

/-- Suma de la estimación de una fila con constantes uniformes [sublineal.tex:12-21]. -/
theorem sublineal_de_filas {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n m : ℕ, N ≤ n → 4*m ≤ n → 0 < n →
      |Real.log (mediaLat m n (fun σ => Real.exp (Yfila σ))) - f0 ((m : ℝ)/n)/n| ≤
      C*((m : ℝ)^2/(n : ℝ)^3+1/(n : ℝ)^2)) : TeoremaS := by
  refine ⟨max N 2, C+1, ?_⟩
  intro n k hn hk h4
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let rat := Real.log ((L k n : ℝ)/Atilde k n)
  let err := (k : ℝ)/(n : ℝ)^2+(k : ℝ)^3/(n : ℝ)^3
  have h0 : |rat - PhiN n k| ≤ C*err := by
    dsimp [rat, err]
    rw [log_L_div_Atilde_eq_suma_log_media k n hn2 (by omega), PhiN, sum_div, ← sum_sub_distrib]
    apply suma_residuos hC hn'
    intro i hi
    exact h n i hN (by have hh := mem_range.mp hi; omega) (by omega)
  have he : 0 ≤ err := by dsimp [err]; positivity
  refine ⟨h0.trans (by nlinarith), ?_⟩
  calc
    _ = |(rat-PhiN n k) + (PhiN n k + (k : ℝ)*(k-1 : ℝ)/(12*(n : ℝ)^2))| := by dsimp [rat]; congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ C*err + (k : ℝ)^3/(n : ℝ)^3 := add_le_add h0 (error_PhiN (by omega) h4)
    _ ≤ _ := by dsimp [err]; nlinarith [show 0 ≤ (k : ℝ)/(n : ℝ)^2 by positivity]

end Erdos725.Articulo1
