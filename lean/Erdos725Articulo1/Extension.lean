import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1

/-- El símbolo `j` sigue libre en la columna `i` [identidades.tex:3–16]. -/
def Residual {k n : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  ∀ r, σ r i ≠ j

instance {k n : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) : DecidableRel (Residual σ) :=
  fun i j => inferInstanceAs (Decidable (∀ r, σ r i ≠ j))

private theorem card_libres {k n : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    (univ.filter fun j => ∀ r, f r ≠ j).card = n - k := by
  classical
  have he : (univ.filter fun j => ∀ r, f r ≠ j) = univ \ univ.image f := by
    ext j
    simp
  rw [he, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hf]
  simp

/-- Todas las filas de la máscara residual tienen grado `n - k` [identidades.tex:3–16]. -/
theorem residual_fila {k n : ℕ} {σ : Fin k → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (i : Fin n) : (univ.filter (Residual σ i)).card = n - k := by
  apply card_libres (fun r => σ r i)
  intro r r' he
  exact Classical.byContradiction fun hne => hσ r r' hne i he

/-- Todas las columnas de la máscara residual tienen grado `n - k` [identidades.tex:3–16]. -/
theorem residual_columna {k n : ℕ} {σ : Fin k → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (j : Fin n) : (univ.filter fun i => Residual σ i j).card = n - k := by
  classical
  have he : (univ.filter fun i => Residual σ i j) =
      (univ.filter fun i => ∀ r, (σ r).symm j ≠ i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Residual]
    constructor
    · intro h r hi
      apply h r
      rw [← hi, (σ r).apply_symm_apply]
    · intro h r hi
      apply h r
      rw [← hi, (σ r).symm_apply_apply]
  rw [he]
  apply card_libres (fun r => (σ r).symm j)
  intro r r' heq
  change (σ r).symm j = (σ r').symm j at heq
  by_contra hne
  apply hσ r r' hne ((σ r).symm j)
  rw [(σ r).apply_symm_apply, heq, (σ r').apply_symm_apply]

/-- Hall da una nueva fila para cada rectángulo cuya altura es menor que su orden
[identidades.tex:35]. -/
theorem existe_emparejamiento_residual {k n : ℕ} {σ : Fin k → Equiv.Perm (Fin n)}
    (hσ : EsLatino σ) (hk : k < n) : (Emparejamientos (Residual σ)).Nonempty := by
  classical
  let t (i : Fin n) := univ.filter (Residual σ i)
  have hh (s : Finset (Fin n)) : s.card ≤ (s.biUnion t).card := by
    let v := s.biUnion t
    have hdeg (i : Fin n) (hi : i ∈ s) : (v.filter (Residual σ i)).card = n - k := by
      have he : v.filter (Residual σ i) = t i := by
        ext j
        simp only [t, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun hj => ⟨mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hj⟩⟩, hj⟩⟩
      rw [he]
      exact residual_fila hσ i
    have hm : s.card * (n - k) ≤ v.card * (n - k) := calc
      s.card * (n - k) = ∑ i ∈ s, (n - k) := by simp
      _ = ∑ i ∈ s, ∑ j ∈ v, if Residual σ i j then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← card_filter, hdeg i hi]
      _ = ∑ j ∈ v, ∑ i ∈ s, if Residual σ i j then 1 else 0 := sum_comm
      _ ≤ ∑ j ∈ v, (n - k) := by
        apply sum_le_sum
        intro j _
        rw [← card_filter, ← residual_columna hσ j]
        exact card_le_card (filter_subset_filter _ (subset_univ s))
      _ = v.card * (n - k) := by simp
    exact Nat.le_of_mul_le_mul_right hm (Nat.sub_pos_of_lt hk)
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  exact ⟨π, mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp (ht i)).2⟩⟩

end Erdos725.Articulo1
