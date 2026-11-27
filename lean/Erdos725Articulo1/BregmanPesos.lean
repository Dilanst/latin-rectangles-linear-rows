import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1.BregmanFinito

variable {n : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M]

/-- Columnas de la fila i disponibles tras leer las filas anteriores en el orden ρ. -/
def opciones (ρ σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun b => M i b ∧ ∀ j, ρ j < ρ i → σ j ≠ b

theorem elegido_mem (ρ : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Emparejamientos M)
    (i : Fin n) : σ i ∈ opciones M ρ σ i := by
  refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2 i, ?_⟩
  intro j hj heq
  exact hj.ne (congrArg ρ (σ.injective heq))

private def pendientes (ρ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun j => t ≤ (ρ j).val

private theorem peso_parcial (ρ : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n)
    (T : Finset (Equiv.Perm (Fin n))) (hT : T ⊆ Emparejamientos M)
    (hprev : ∀ σ ∈ T, ∀ τ ∈ T, ∀ j : Fin n, (ρ j).val < t → σ j = τ j) :
    (∑ σ ∈ T, ∏ j ∈ pendientes ρ t, ((opciones M ρ σ j).card : ℝ)⁻¹) ≤ 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hn : t = n
  · have hempty : pendientes ρ t = ∅ := by
      ext j
      simp [pendientes, hn, (ρ j).isLt.not_ge]
    have hcard : T.card ≤ 1 := card_le_one.mpr fun σ hσ τ hτ =>
      Equiv.ext fun j => hprev σ hσ τ hτ j (hn ▸ (ρ j).isLt)
    simpa [hempty] using (show (T.card : ℝ) ≤ 1 by exact_mod_cast hcard)
  have htn : t < n := lt_of_le_of_ne ht hn
  let i := ρ.symm ⟨t,htn⟩
  have hi : (ρ i).val = t := by simp [i]
  have hi' : i ∉ pendientes ρ (t+1) := by simp [pendientes,hi]
  have hrows : pendientes ρ t = insert i (pendientes ρ (t+1)) := by
    ext j
    simp only [pendientes, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hj
      rcases eq_or_lt_of_le hj with heq | hlt
      · exact Or.inl (ρ.injective (Fin.ext (heq.symm.trans hi.symm)))
      · exact Or.inr hlt
    · rintro (rfl|hh)
      · exact hi.ge
      · omega
  obtain ⟨σ₀,hσ₀⟩ := hne
  let A := opciones M ρ σ₀ i
  have hA (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ T) : opciones M ρ σ i = A := by
    ext b
    simp only [A, opciones, mem_filter, mem_univ, true_and]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [hprev σ hσ σ₀ hσ₀ j (show (ρ j).val < t by rw [← hi]; exact hj)]
  have hmap (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ T) : σ i ∈ A := by
    rw [← hA σ hσ]
    exact elegido_mem M ρ (hT hσ) i
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast (card_pos.mpr ⟨_, hmap σ₀ hσ₀⟩)
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _b ∈ A, (A.card : ℝ)⁻¹ := by
      apply sum_le_sum
      intro b _
      let T' := T.filter (fun σ => σ i = b)
      have hT' : T' ⊆ Emparejamientos M := fun _ hz => hT (mem_filter.mp hz).1
      have hprev' : ∀ σ ∈ T', ∀ τ ∈ T', ∀ j : Fin n, (ρ j).val < t+1 → σ j = τ j := by
        intro σ hσ τ hτ j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact hprev σ (mem_filter.mp hσ).1 τ (mem_filter.mp hτ).1 j hlt
        · have hji : j=i := ρ.injective (Fin.ext (heq.trans hi.symm))
          rw [hji, (mem_filter.mp hσ).2, (mem_filter.mp hτ).2]
      have hind := peso_parcial ρ (t+1) htn T' hT' hprev'
      calc
        _ = ∑ σ ∈ T', (A.card : ℝ)⁻¹ * ∏ j ∈ pendientes ρ (t+1), ((opciones M ρ σ j).card : ℝ)⁻¹ := by
          apply sum_congr rfl
          intro σ hσ
          rw [hrows, prod_insert hi', hA σ (mem_filter.mp hσ).1]
        _ ≤ _ := by rw [← mul_sum]; simpa using mul_le_mul_of_nonneg_left hind (inv_nonneg.mpr hcard.le)
    _ = _ := by simp [hcard.ne']
termination_by n-t
decreasing_by omega

/-- La suma de las probabilidades de completar un emparejamiento por elecciones sucesivas es ≤ 1. -/
theorem suma_pesos (ρ : Equiv.Perm (Fin n)) :
    (∑ σ ∈ Emparejamientos M, ∏ j, ((opciones M ρ σ j).card : ℝ)⁻¹) ≤ 1 := by
  simpa [pendientes] using peso_parcial M ρ 0 (Nat.zero_le _) (Emparejamientos M) (fun _ h => h)
    (fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim)

end Erdos725.Articulo1.BregmanFinito
