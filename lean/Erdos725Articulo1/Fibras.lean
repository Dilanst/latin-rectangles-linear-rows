import Erdos725Articulo1.Extension

open Finset

namespace Erdos725.Articulo1

variable {m n : ℕ}

/-- Rectángulos que dan las filas prescritas al borrar la fila de índice `r`. -/
def FibraFila (r : Fin (m + 1)) (σ : Fin m → Equiv.Perm (Fin n)) :=
  (Lat (m + 1) n).filter fun T => r.removeNth T = σ

theorem latino_iff_borrar_fila (r : Fin (m + 1)) (T : Fin (m + 1) → Equiv.Perm (Fin n)) :
    EsLatino T ↔ EsLatino (r.removeNth T) ∧
      T r ∈ Emparejamientos (Residual (r.removeNth T)) := by
  classical
  constructor
  · intro h
    constructor
    · intro a b hab i
      exact h _ _ (fun e => hab (Fin.succAbove_right_injective e)) i
    · apply Finset.mem_filter.mpr
      exact ⟨mem_univ _, fun i a => h _ _ (Fin.succAbove_ne r a) i⟩
  · rintro ⟨h, hp⟩ a b hab i
    have hp' : ∀ j c, T (r.succAbove c) j ≠ T r j := (Finset.mem_filter.mp hp).2
    rcases r.eq_self_or_eq_succAbove a with ha | ⟨c, ha⟩
    · subst a
      rcases r.eq_self_or_eq_succAbove b with hb | ⟨d, hb⟩
      · exact (hab hb.symm).elim
      · subst b
        exact (hp' i d).symm
    · subst a
      rcases r.eq_self_or_eq_succAbove b with hb | ⟨d, hb⟩
      · subst b
        exact hp' i c
      · subst b
        exact h c d (fun e => hab (congrArg _ e)) i

/-- La evaluación en `r` y la inserción de una permutación son inversas en cada fibra.
El recuento se conserva al restringir la fila a cualquier evento. -/
theorem card_evento_fibra (r : Fin (m + 1)) {σ : Fin m → Equiv.Perm (Fin n)}
    (hσ : EsLatino σ) (E : Finset (Equiv.Perm (Fin n))) :
    ((FibraFila r σ).filter fun T => T r ∈ E).card =
      ((Emparejamientos (Residual σ)).filter fun p => p ∈ E).card := by
  classical
  refine Finset.card_bij' (fun T _ => T r) (fun p _ => r.insertNth p σ) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hf, hE⟩ := Finset.mem_filter.mp hT
    obtain ⟨hL, hresto⟩ := Finset.mem_filter.mp hf
    have h := ((latino_iff_borrar_fila r T).mp (Finset.mem_filter.mp hL).2).2
    exact Finset.mem_filter.mpr ⟨hresto ▸ h, hE⟩
  · intro p hp
    obtain ⟨hM, hE⟩ := Finset.mem_filter.mp hp
    have hT : EsLatino (r.insertNth p σ) := by
      apply (latino_iff_borrar_fila r _).mpr
      simpa only [Fin.removeNth_insertNth, Fin.insertNth_apply_same] using And.intro hσ hM
    simp [FibraFila, Lat, hT, hE]
  · intro T hT
    have hresto := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    exact Fin.insertNth_eq_iff.mpr ⟨rfl, hresto.symm⟩
  · intro p _
    exact Fin.insertNth_apply_same _ _ _

theorem card_fibra_fila (r : Fin (m + 1)) {σ : Fin m → Equiv.Perm (Fin n)}
    (hσ : EsLatino σ) :
    (FibraFila r σ).card = (Emparejamientos (Residual σ)).card := by
  simpa using card_evento_fibra r hσ univ

/-- Lema 6.3. Bajo la ley uniforme, la probabilidad condicional de cualquier evento
de la fila coincide con su proporción entre los emparejamientos del resto. -/
theorem ley_condicional_fila (r : Fin (m + 1)) {σ : Fin m → Equiv.Perm (Fin n)}
    (hσ : EsLatino σ) (hm : m < n) (E : Finset (Equiv.Perm (Fin n))) :
    0 < (FibraFila r σ).card ∧
      (((FibraFila r σ).filter fun T => T r ∈ E).card : ℝ) / (FibraFila r σ).card =
      (((Emparejamientos (Residual σ)).filter fun p => p ∈ E).card : ℝ) /
        (Emparejamientos (Residual σ)).card := by
  rw [card_fibra_fila r hσ, card_evento_fibra r hσ E]
  exact ⟨Finset.card_pos.mpr (existe_emparejamiento_residual hσ hm), rfl⟩

/-- La partición por las primeras `m` filas cuenta todos los rectángulos de altura `m+1`. -/
theorem L_succ_eq_suma_emparejamientos (m n : ℕ) :
    L (m + 1) n = ∑ σ ∈ Lat m n, (Emparejamientos (Residual σ)).card := by
  classical
  let r := Fin.last m
  have hmap : (Lat (m + 1) n : Set _).MapsTo
      (fun T : Fin (m + 1) → Equiv.Perm (Fin n) => fun a => T (r.succAbove a))
      (Lat m n : Set _) := by
    intro T hT
    exact Finset.mem_filter.mpr ⟨mem_univ _, ((latino_iff_borrar_fila r T).mp
      (Finset.mem_filter.mp hT).2).1⟩
  calc
    L (m + 1) n = ∑ σ ∈ Lat m n, (FibraFila r σ).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = _ := Finset.sum_congr rfl fun σ hσ => card_fibra_fila r (Finset.mem_filter.mp hσ).2

/-- Esperanza de una función bajo la ley uniforme sobre los rectángulos. -/
noncomputable def mediaLat (m n : ℕ) (f : (Fin m → Equiv.Perm (Fin n)) → ℝ) : ℝ :=
  (∑ σ ∈ Lat m n, f σ) / L m n

/-- Lema 3.1(a), cociente de recuentos y media del permanente residual. -/
theorem cociente_L_eq_media_permanente (m n : ℕ) :
    (L (m + 1) n : ℝ) / L m n = mediaLat m n (fun σ => (matriz (Residual σ)).permanent) := by
  unfold mediaLat
  rw [L_succ_eq_suma_emparejamientos, Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => card_emparejamientos_eq_permanent _

/-- Factor de un paso en la normalización de Li [identidades.tex:15]. -/
noncomputable def factorD (m n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (1 - (m : ℝ) / n) ^ n * Real.exp ((m : ℝ) / ((n : ℝ) - m) / 2)

theorem factorD_pos (hm : m < n) : 0 < factorD m n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  have hbase := sub_pos.mpr ((div_lt_one hn).mpr hmn)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold factorD
  positivity

/-- La variable de una fila es el logaritmo del permanente residual dividido por `D_m`. -/
noncomputable def Yfila (σ : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  Real.log ((matriz (Residual σ)).permanent / factorD m n)

theorem media_exp_Yfila (hm : m < n) :
    mediaLat m n (fun σ => Real.exp (Yfila σ)) =
      (L (m + 1) n : ℝ) / L m n / factorD m n := by
  rw [cociente_L_eq_media_permanente]
  unfold mediaLat
  have he : (∑ σ ∈ Lat m n, Real.exp (Yfila σ)) =
      ∑ σ ∈ Lat m n, (matriz (Residual σ)).permanent / factorD m n := by
    apply sum_congr rfl
    intro σ hσ
    have hpos := card_pos.mpr (existe_emparejamiento_residual (Finset.mem_filter.mp hσ).2 hm)
    have hp : 0 < (matriz (Residual σ)).permanent := by
      rw [← card_emparejamientos_eq_permanent]
      exact_mod_cast hpos
    exact Real.exp_log (div_pos hp (factorD_pos hm))
  rw [he, ← Finset.sum_div]
  ring

/-- Lema 3.1(a), identidad exacta para el logaritmo del cociente normalizado. -/
theorem log_L_div_Atilde_eq_suma_log_media (k n : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    Real.log ((L k n : ℝ) / Atilde k n) =
      ∑ m ∈ range k, Real.log (mediaLat m n (fun σ => Real.exp (Yfila σ))) := by
  induction k with
  | zero => simp [L_cero, Atilde_cero]
  | succ k ih =>
    have hm : k < n := by omega
    have hprev : (0 : ℝ) < L k n := by exact_mod_cast L_pos k n hm.le
    have hnext : (0 : ℝ) < L (k + 1) n := by exact_mod_cast L_pos (k + 1) n hk
    have hA := Atilde_pos k n hm.le hn
    have hD := factorD_pos hm
    have hstep : Atilde (k + 1) n = Atilde k n * factorD k n := by
      rw [Atilde_eq_prod _ _ hk, Finset.prod_range_succ, Atilde_eq_prod _ _ hm.le]
      rfl
    rw [Finset.sum_range_succ, ← ih hm.le, media_exp_Yfila hm, hstep,
      Real.log_div hnext.ne' (mul_pos hA hD).ne', Real.log_mul hA.ne' hD.ne',
      Real.log_div hprev.ne' hA.ne', Real.log_div (div_pos hnext hprev).ne' hD.ne',
      Real.log_div hnext.ne' hprev.ne']
    ring

end Erdos725.Articulo1
