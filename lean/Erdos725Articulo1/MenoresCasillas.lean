import Erdos725Articulo1.Enunciados

open Finset Matrix

namespace Erdos725.Articulo1

/-- Menor obtenido al borrar la fila i y la columna j de una máscara binaria. -/
def MenorCasilla {n : ℕ} (M : Fin (n+1) → Fin (n+1) → Prop) (i j : Fin (n+1)) :
    Fin n → Fin n → Prop := fun a b => M (i.succAbove a) (j.succAbove b)

instance {n : ℕ} (M : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel M] (i j : Fin (n+1)) :
    DecidableRel (MenorCasilla M i j) := fun a b => inferInstanceAs (Decidable (M (i.succAbove a) (j.succAbove b)))

def insertarCasilla {n : ℕ} (i j : Fin (n+1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  ((finSuccEquiv' i).trans τ.optionCongr).trans (finSuccEquiv' j).symm

@[simp] theorem insertar_fijada {n : ℕ} (i j : Fin (n+1)) (τ : Equiv.Perm (Fin n)) :
    insertarCasilla i j τ i = j := by simp [insertarCasilla]

@[simp] theorem insertar_restante {n : ℕ} (i j : Fin (n+1)) (τ : Equiv.Perm (Fin n)) (u : Fin n) :
    insertarCasilla i j τ (i.succAbove u) = j.succAbove (τ u) := by simp [insertarCasilla]

private theorem existe_insertar {n : ℕ} (i j : Fin (n+1)) (π : Equiv.Perm (Fin (n+1)))
    (hπ : π i = j) : ∃ τ, insertarCasilla i j τ = π := by
  let e := ((finSuccEquiv' i).symm.trans π).trans (finSuccEquiv' j)
  have h₀ : e none = none := by simp [e,hπ]
  have hmap : (Equiv.removeNone e).optionCongr = e := by rw [map_equiv_removeNone,h₀]; simp
  refine ⟨Equiv.removeNone e,?_⟩
  ext k
  simp [insertarCasilla,hmap,e]

private theorem emparejamiento_insertar {n : ℕ} {M : Fin (n+1) → Fin (n+1) → Prop}
    [DecidableRel M] {i j : Fin (n+1)} (hij : M i j) (τ : Equiv.Perm (Fin n)) :
    insertarCasilla i j τ ∈ Emparejamientos M ↔ τ ∈ Emparejamientos (MenorCasilla M i j) := by
  simp only [Emparejamientos,mem_filter,mem_univ,true_and]
  constructor
  · intro h u
    simpa [MenorCasilla] using h (i.succAbove u)
  · intro h k
    rcases i.eq_self_or_eq_succAbove k with hki | ⟨u,hku⟩
    · simpa [hki] using hij
    · simpa [hku,MenorCasilla] using h u

/-- La biyección conserva cualquier condición adicional sobre la permutación [casillas.tex:10–14]. -/
theorem cuenta_fijada_con_condicion {n : ℕ} {M : Fin (n+1) → Fin (n+1) → Prop}
    [DecidableRel M] {i j : Fin (n+1)} (hij : M i j) (P : Equiv.Perm (Fin (n+1)) → Prop)
    [DecidablePred P] :
    ((Emparejamientos M).filter fun π => π i=j ∧ P π).card =
      ((Emparejamientos (MenorCasilla M i j)).filter fun τ => P (insertarCasilla i j τ)).card := by
  classical
  symm
  apply card_bij (fun τ _ => insertarCasilla i j τ)
  · intro τ hτ
    obtain ⟨hm,hp⟩ := mem_filter.mp hτ
    exact mem_filter.mpr ⟨(emparejamiento_insertar hij τ).mpr hm,insertar_fijada _ _ _, hp⟩
  · intro τ _ υ _ he
    apply Equiv.ext
    intro u
    have hu := congrArg (fun e : Equiv.Perm (Fin (n+1)) => e (i.succAbove u)) he
    simpa using hu
  · intro π hπ
    obtain ⟨hm,hi,hp⟩ := mem_filter.mp hπ
    obtain ⟨τ,hτ⟩ := existe_insertar i j π hi
    exact ⟨τ,mem_filter.mpr ⟨(emparejamiento_insertar hij τ).mp (hτ ▸ hm),hτ ▸ hp⟩,hτ⟩

theorem cuenta_casilla_menor {n : ℕ} {M : Fin (n+1) → Fin (n+1) → Prop}
    [DecidableRel M] {i j : Fin (n+1)} (hij : M i j) :
    ((Emparejamientos M).filter fun π => π i=j).card = (Emparejamientos (MenorCasilla M i j)).card := by
  simpa using cuenta_fijada_con_condicion hij (fun _ => True)

theorem cuenta_dos_casillas_menor {n : ℕ} {M : Fin (n+2) → Fin (n+2) → Prop}
    [DecidableRel M] {i j : Fin (n+2)} {u v : Fin (n+1)} (hij : M i j)
    (huv : M (i.succAbove u) (j.succAbove v)) :
    ((Emparejamientos M).filter fun π => π i=j ∧ π (i.succAbove u)=j.succAbove v).card =
      (Emparejamientos (MenorCasilla (MenorCasilla M i j) u v)).card := by
  rw [cuenta_fijada_con_condicion hij (fun π => π (i.succAbove u)=j.succAbove v)]
  simpa only [insertar_restante,Fin.succAbove_right_inj] using
    cuenta_casilla_menor (M := MenorCasilla M i j) huv

theorem prob_casilla_eq_cociente {n : ℕ} {M : Fin (n+1) → Fin (n+1) → Prop}
    [DecidableRel M] {i j : Fin (n+1)} (hij : M i j) :
    (((Emparejamientos M).filter fun π => π i=j).card : ℝ)/(Emparejamientos M).card =
      (matriz (MenorCasilla M i j)).permanent/(matriz M).permanent := by
  rw [cuenta_casilla_menor hij,card_emparejamientos_eq_permanent,card_emparejamientos_eq_permanent]

theorem prob_dos_casillas_eq_cociente {n : ℕ} {M : Fin (n+2) → Fin (n+2) → Prop}
    [DecidableRel M] {i j : Fin (n+2)} {u v : Fin (n+1)} (hij : M i j)
    (huv : M (i.succAbove u) (j.succAbove v)) :
    (((Emparejamientos M).filter fun π => π i=j ∧ π (i.succAbove u)=j.succAbove v).card : ℝ)/
      (Emparejamientos M).card =
      (matriz (MenorCasilla (MenorCasilla M i j) u v)).permanent/(matriz M).permanent := by
  rw [cuenta_dos_casillas_menor hij huv,card_emparejamientos_eq_permanent,card_emparejamientos_eq_permanent]

end Erdos725.Articulo1
