import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1.BregmanFinito

variable {n : ℕ}

/-- Número de elementos de s que aparecen desde la posición de i, incluida. -/
def rango (s : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (s.filter fun j => ρ i ≤ ρ j).card

private theorem suma_log_rangos (s : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) :
    ∑ i ∈ s, Real.log (rango s ρ i : ℝ) = Real.log (s.card.factorial : ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image ρ hs
    have hfirst : rango s ρ i = s.card := by
      unfold rango
      rw [filter_eq_self.mpr hmin]
    have herase (j : Fin n) (hj : j ∈ s.erase i) : rango s ρ j = rango (s.erase i) ρ j := by
      unfold rango
      congr 1
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hy,hle⟩
        refine ⟨⟨?_,hy⟩,hle⟩
        rintro rfl
        exact (ne_of_mem_erase hj) (ρ.injective (le_antisymm hle (hmin j (mem_of_mem_erase hj))))
      · tauto
    have hcard := card_erase_add_one hi
    have hf : s.card.factorial = s.card * (s.erase i).card.factorial := by
      conv_lhs => rw [← hcard, Nat.factorial_succ]
      rw [hcard]
    have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    have hfac : (0 : ℝ) < (s.erase i).card.factorial := by exact_mod_cast Nat.factorial_pos _
    have hlog (j : Fin n) (hj : j ∈ s.erase i) : Real.log (rango s ρ j : ℝ) =
        Real.log (rango (s.erase i) ρ j : ℝ) := by rw [herase j hj]
    rw [← add_sum_erase s _ hi, hfirst, sum_congr rfl hlog, hf]
    rw [ih _ (erase_ssubset hi), Nat.cast_mul, Real.log_mul hc.ne' hfac.ne']

private theorem rango_swap (s : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hi : i ∈ s) (hj : j ∈ s) :
    rango s ((Equiv.swap i j).trans ρ) i = rango s ρ j := by
  let e := Equiv.swap i j
  have he (y : Fin n) : e y ∈ s ↔ y ∈ s := by
    by_cases hy : y=i
    · simp [hy,e,hi,hj]
    by_cases hz : y=j
    · simp [hz,e,hi,hj]
    simp [e, Equiv.swap_apply_of_ne_of_ne hy hz]
  unfold rango
  apply card_bij (fun y _ => e y)
  · intro y hy
    exact mem_filter.mpr ⟨(he y).mpr (mem_filter.mp hy).1, by simpa [e] using (mem_filter.mp hy).2⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro y hy
    refine ⟨e y,mem_filter.mpr ⟨(he y).mpr (mem_filter.mp hy).1, ?_⟩, ?_⟩
    · simpa [e] using (mem_filter.mp hy).2
    · simp [e]

/-- Suma de los logaritmos de los rangos sobre todos los órdenes de las filas. -/
theorem suma_ordenes_log_rango (s : Finset (Fin n)) {i : Fin n} (hi : i ∈ s) :
    (∑ ρ : Equiv.Perm (Fin n), Real.log (rango s ρ i : ℝ)) =
      Fintype.card (Equiv.Perm (Fin n)) * (Real.log (s.card.factorial : ℝ) / s.card) := by
  have hswap (j : Fin n) (hj : j ∈ s) : (∑ ρ : Equiv.Perm (Fin n), Real.log (rango s ρ j : ℝ)) =
        ∑ ρ : Equiv.Perm (Fin n), Real.log (rango s ρ i : ℝ) := by
    let f := fun ρ : Equiv.Perm (Fin n) => Real.log (rango s ρ i : ℝ)
    calc
      _ = ∑ ρ : Equiv.Perm (Fin n), f (ρ * Equiv.swap i j) := by
        apply sum_congr rfl
        intro ρ _
        rw [show ρ * Equiv.swap i j = (Equiv.swap i j).trans ρ from rfl]
        simp only [f, rango_swap s ρ hi hj]
      _ = _ := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f
  have hdouble : (s.card : ℝ) * (∑ ρ : Equiv.Perm (Fin n), Real.log (rango s ρ i : ℝ)) =
      Fintype.card (Equiv.Perm (Fin n)) * Real.log (s.card.factorial : ℝ) := by
    calc
      _ = ∑ j ∈ s, ∑ ρ : Equiv.Perm (Fin n), Real.log (rango s ρ j : ℝ) := by
        rw [sum_congr rfl hswap]
        simp
      _ = _ := by rw [sum_comm]; simp only [suma_log_rangos, sum_const, card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) < s.card := by exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩)
  rw [← mul_div_assoc]
  exact (eq_div_iff hc.ne').mpr (by linarith only [hdouble])

end Erdos725.Articulo1.BregmanFinito
