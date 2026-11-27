import Erdos725Articulo1.Caminos

open Finset Relation

namespace Erdos725.Articulo1

variable {m n : ℕ}

def colLi (σ : Fin m → Equiv.Perm (Fin n)) (i : Fin n) (r : Fin m) : Fin n := σ r i

theorem colLi_inyectiva {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (i : Fin n) :
    Function.Injective (colLi σ i) := by
  intro r q e
  by_contra hr
  exact hσ r q hr i e

private def cambia (C : Finset (Fin n)) (f g : Fin m → Fin n) (r : Fin m) :=
  if f r ∈ C then g r else f r

private theorem cambia_mem {C : Finset (Fin n)} {f g : Fin m → Fin n}
    (hc : ∀ r, f r ∈ C ↔ g r ∈ C) (r : Fin m) : cambia C f g r ∈ C ↔ f r ∈ C := by
  by_cases h : f r ∈ C <;> simp [cambia, h, (hc r).mp]

private theorem cambia_inyectiva {C : Finset (Fin n)} {f g : Fin m → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) (hc : ∀ r, f r ∈ C ↔ g r ∈ C) :
    Function.Injective (cambia C f g) := by
  intro r q e
  have hiff : f r ∈ C ↔ f q ∈ C := (cambia_mem hc r).symm.trans (e ▸ cambia_mem hc q)
  by_cases h : f r ∈ C
  · exact hg (by simpa [cambia, h, hiff.mp h] using e)
  · exact hf (by simpa [cambia, h, mt hiff.mpr h] using e)

private theorem rango_cambia {C : Finset (Fin n)} {f g : Fin m → Fin n} (hc : ∀ r, f r ∈ C ↔ g r ∈ C)
    (v : Fin n) : v ∈ Set.range (cambia C f g) ↔
      (v ∈ C ∧ v ∈ Set.range g) ∨ (v ∉ C ∧ v ∈ Set.range f) := by
  constructor
  · rintro ⟨r, rfl⟩
    by_cases h : f r ∈ C
    · rw [show cambia C f g r = g r from if_pos h]
      exact Or.inl ⟨(hc r).mp h, r, rfl⟩
    · rw [show cambia C f g r = f r from if_neg h]
      exact Or.inr ⟨h, r, rfl⟩
  · rintro (⟨hv, r, rfl⟩ | ⟨hv, r, rfl⟩)
    · exact ⟨r, if_pos ((hc r).mpr hv)⟩
    · exact ⟨r, if_neg hv⟩

/-- Intercambio de columnas en las filas cuyas aristas pertenecen a la componente de `s`. -/
noncomputable def giroLi (σ : Fin m → Equiv.Perm (Fin n)) (i h s : Fin n) :
    Fin m → Equiv.Perm (Fin n) := fun r =>
  if colLi σ i r ∈ Componente (colLi σ i) (colLi σ h) s then
    (Equiv.swap i h).trans (σ r) else σ r

variable {σ : Fin m → Equiv.Perm (Fin n)} {i h s t : Fin n}

private theorem giro_izq :
    colLi (giroLi σ i h s) i = cambia (Componente (colLi σ i) (colLi σ h) s) (colLi σ i) (colLi σ h) := by
  funext r
  change (giroLi σ i h s r) i = _
  by_cases hr : colLi σ i r ∈ Componente (colLi σ i) (colLi σ h) s
  · simp only [giroLi, cambia, if_pos hr, Equiv.trans_apply, Equiv.swap_apply_left]
    rfl
  · simp only [giroLi, cambia, if_neg hr]
    rfl

private theorem giro_der :
    colLi (giroLi σ i h s) h = cambia (Componente (colLi σ i) (colLi σ h) s) (colLi σ h) (colLi σ i) := by
  funext r
  change (giroLi σ i h s r) h = _
  have hc := arista_en_componente (f := colLi σ i) (g := colLi σ h) s r
  by_cases hr : colLi σ i r ∈ Componente (colLi σ i) (colLi σ h) s
  · simp only [giroLi, cambia, if_pos hr, if_pos (hc.mp hr), Equiv.trans_apply, Equiv.swap_apply_right]
    rfl
  · simp only [giroLi, cambia, if_neg hr, if_neg (mt hc.mpr hr)]
    rfl

theorem giro_otra_columna {j : Fin n} (hji : j ≠ i) (hjh : j ≠ h) :
    colLi (giroLi σ i h s) j = colLi σ j := by
  funext r
  change (giroLi σ i h s r) j = σ r j
  by_cases hr : colLi σ i r ∈ Componente (colLi σ i) (colLi σ h) s <;>
    simp [giroLi, hr, Equiv.swap_apply_of_ne_of_ne hji hjh]

theorem giro_latino (hσ : EsLatino σ) : EsLatino (giroLi σ i h s) := by
  intro r q hr j
  change colLi _ j r ≠ colLi _ j q
  have hc := arista_en_componente (f := colLi σ i) (g := colLi σ h) s
  by_cases hji : j = i
  · subst j
    rw [giro_izq]
    exact fun e => hr (cambia_inyectiva (colLi_inyectiva hσ i) (colLi_inyectiva hσ h) hc e)
  by_cases hjh : j = h
  · subst j
    rw [giro_der]
    exact fun e => hr (cambia_inyectiva (colLi_inyectiva hσ h) (colLi_inyectiva hσ i) (fun r => (hc r).symm) e)
  rw [giro_otra_columna hji hjh]
  exact hσ r q hr j

theorem rango_giro_izq (v : Fin n) :
    v ∈ Set.range (colLi (giroLi σ i h s) i) ↔
      (v ∈ Componente (colLi σ i) (colLi σ h) s ∧ v ∈ Set.range (colLi σ h)) ∨
      (v ∉ Componente (colLi σ i) (colLi σ h) s ∧ v ∈ Set.range (colLi σ i)) := by
  rw [giro_izq]
  exact rango_cambia (arista_en_componente s) v

theorem rango_giro_der (v : Fin n) :
    v ∈ Set.range (colLi (giroLi σ i h s) h) ↔
      (v ∈ Componente (colLi σ i) (colLi σ h) s ∧ v ∈ Set.range (colLi σ i)) ∨
      (v ∉ Componente (colLi σ i) (colLi σ h) s ∧ v ∈ Set.range (colLi σ h)) := by
  rw [giro_der]
  exact rango_cambia (fun r => (arista_en_componente s r).symm) v

private theorem eqv_aristas {f g f' g' : Fin m → Fin n}
    (hfg : ∀ r, EqvGen (Arco f' g') (f r) (g r)) {a b : Fin n} (e : EqvGen (Arco f g) a b) :
    EqvGen (Arco f' g') a b := by
  induction e with
  | rel a b e => obtain ⟨r, rfl, rfl⟩ := e; exact hfg r
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact EqvGen.trans _ _ _ ih ih'

private theorem equivalencia_giro (a b : Fin n) :
    EqvGen (Arco (colLi (giroLi σ i h s) i) (colLi (giroLi σ i h s) h)) a b ↔
    EqvGen (Arco (colLi σ i) (colLi σ h)) a b := by
  rw [giro_izq, giro_der]
  let f := colLi σ i
  let g := colLi σ h
  let C := Componente f g s
  have hc : ∀ r, f r ∈ C ↔ g r ∈ C := arista_en_componente s
  change EqvGen (Arco (cambia C f g) (cambia C g f)) a b ↔ EqvGen (Arco f g) a b
  constructor
  · apply eqv_aristas
    intro r
    have e : EqvGen (Arco f g) (f r) (g r) := EqvGen.rel _ _ ⟨r, rfl, rfl⟩
    by_cases hr : f r ∈ C
    · simpa only [cambia, if_pos hr, if_pos ((hc r).mp hr)] using EqvGen.symm _ _ e
    · simpa only [cambia, if_neg hr, if_neg (mt (hc r).mpr hr)] using e
  · apply eqv_aristas
    intro r
    have e : EqvGen (Arco (cambia C f g) (cambia C g f)) (cambia C f g r) (cambia C g f r) :=
      EqvGen.rel _ _ ⟨r, rfl, rfl⟩
    by_cases hr : f r ∈ C
    · simpa only [cambia, if_pos hr, if_pos ((hc r).mp hr)] using EqvGen.symm _ _ e
    · simpa only [cambia, if_neg hr, if_neg (mt (hc r).mpr hr)] using e

theorem componente_giro (ht : t ∈ Componente (colLi σ i) (colLi σ h) s) :
    Componente (colLi (giroLi σ i h s) i) (colLi (giroLi σ i h s) h) t =
      Componente (colLi σ i) (colLi σ h) s := by
  ext v
  rw [mem_componente, equivalencia_giro, mem_componente]
  have e := mem_componente.mp ht
  exact ⟨EqvGen.trans _ _ _ e, EqvGen.trans _ _ _ (EqvGen.symm _ _ e)⟩

theorem giro_doble (ht : t ∈ Componente (colLi σ i) (colLi σ h) s) :
    giroLi (giroLi σ i h s) i h t = σ := by
  funext r
  have hc := arista_en_componente (f := colLi σ i) (g := colLi σ h) s
  have hm : colLi (giroLi σ i h s) i r ∈ Componente (colLi σ i) (colLi σ h) s ↔
      colLi σ i r ∈ Componente (colLi σ i) (colLi σ h) s := by
    rw [giro_izq]; exact cambia_mem hc r
  rw [giroLi]
  rw [componente_giro ht]
  by_cases hr : colLi σ i r ∈ Componente (colLi σ i) (colLi σ h) s
  · rw [if_pos (hm.mpr hr)]
    ext x
    simp [giroLi, hr]
  · rw [if_neg (mt hm.mp hr)]
    simp [giroLi, hr]

/-- Símbolo final de la componente orientada desde `s`. -/
noncomputable def extremoLi (hσ : EsLatino σ) (i h : Fin n) {s : Fin n}
    (hs : s ∉ Set.range (colLi σ h)) : Fin n :=
  (unico_fin (colLi_inyectiva hσ i) (colLi_inyectiva hσ h) s hs).choose

theorem extremoLi_spec (hσ : EsLatino σ) (hs : s ∉ Set.range (colLi σ h)) :
    extremoLi hσ i h hs ∈ Componente (colLi σ i) (colLi σ h) s ∧
    extremoLi hσ i h hs ∉ Set.range (colLi σ i) :=
  (unico_fin (colLi_inyectiva hσ i) (colLi_inyectiva hσ h) s hs).choose_spec.1

theorem extremoLi_unico (hσ : EsLatino σ) (hs : s ∉ Set.range (colLi σ h))
    (ht : t ∈ Componente (colLi σ i) (colLi σ h) s) (hi : t ∉ Set.range (colLi σ i)) :
    t = extremoLi hσ i h hs :=
  (unico_fin (colLi_inyectiva hσ i) (colLi_inyectiva hσ h) s hs).choose_spec.2 t ⟨ht, hi⟩

theorem extremoLi_en_der (hσ : EsLatino σ) (hsi : s ∈ Set.range (colLi σ i))
    (hs : s ∉ Set.range (colLi σ h)) : extremoLi hσ i h hs ∈ Set.range (colLi σ h) := by
  obtain ⟨ht, hni⟩ := extremoLi_spec (i := i) hσ hs
  by_contra hnh
  have e := unico_origen (colLi_inyectiva hσ h) hs ht hnh
  exact hni (e.symm ▸ hsi)

private theorem origen_inverso (hσ : EsLatino σ) (hsi : s ∈ Set.range (colLi σ i))
    (hs : s ∉ Set.range (colLi σ h)) :
    extremoLi hσ i h hs ∈ Set.range (colLi (giroLi σ i h s) i) ∧
    extremoLi hσ i h hs ∉ Set.range (colLi (giroLi σ i h s) h) := by
  obtain ⟨ht, hi⟩ := extremoLi_spec (i := i) hσ hs
  rw [rango_giro_izq, rango_giro_der]
  exact ⟨Or.inl ⟨ht, extremoLi_en_der hσ hsi hs⟩, by simp [ht, hi]⟩

theorem extremoLi_inverso (hσ : EsLatino σ) (hsi : s ∈ Set.range (colLi σ i))
    (hs : s ∉ Set.range (colLi σ h)) :
    extremoLi (giro_latino hσ) i h (origen_inverso hσ hsi hs).2 = s := by
  symm
  apply extremoLi_unico
  · rw [componente_giro (extremoLi_spec hσ hs).1]
    exact mem_componente.mpr (EqvGen.refl _)
  · rw [rango_giro_izq]
    have hc : s ∈ Componente (colLi σ i) (colLi σ h) s := mem_componente.mpr (EqvGen.refl _)
    simp [hc, hs]

/-- Ternas de Li con una columna fija `i`; un origen presente en ella y ausente de `h`
determina un único camino no trivial. -/
def TernaLi (m n : ℕ) (i : Fin n) := {u : (Fin m → Equiv.Perm (Fin n)) × Fin n × Fin n //
  EsLatino u.1 ∧ u.2.1 ≠ i ∧ u.2.2 ∈ Set.range (colLi u.1 i) ∧ u.2.2 ∉ Set.range (colLi u.1 u.2.1)}

noncomputable def giroTerna (u : TernaLi m n i) : TernaLi m n i :=
  ⟨(giroLi u.1.1 i u.1.2.1 u.1.2.2, u.1.2.1, extremoLi u.2.1 i u.1.2.1 u.2.2.2.2),
    giro_latino u.2.1, u.2.2.1, origen_inverso u.2.1 u.2.2.2.1 u.2.2.2.2⟩

theorem giroTerna_involutivo : Function.Involutive (giroTerna (m := m) (i := i)) := by
  rintro ⟨⟨σ, h, s⟩, hσ, hi, hsi, hs⟩
  apply Subtype.ext
  exact Prod.ext (giro_doble (extremoLi_spec hσ hs).1)
    (Prod.ext rfl (extremoLi_inverso hσ hsi hs))

/-- Involución que intercambia el rectángulo inicial y el obtenido al invertir el camino. -/
noncomputable def equivGiroLi (m n : ℕ) (i : Fin n) : TernaLi m n i ≃ TernaLi m n i :=
  ⟨giroTerna, giroTerna, giroTerna_involutivo, giroTerna_involutivo⟩

noncomputable instance (m n : ℕ) (i : Fin n) : Fintype (TernaLi m n i) := by
  classical
  unfold TernaLi
  infer_instance

/-- La suma uniforme sobre todas las ternas es simétrica al intercambiar los dos rectángulos. -/
theorem simetria_ternas {α : Type*} [AddCommMonoid α]
    (F : (Fin m → Equiv.Perm (Fin n)) → (Fin m → Equiv.Perm (Fin n)) → α) (i : Fin n) :
    (∑ u : TernaLi m n i, F u.1.1 (giroTerna u).1.1) =
    ∑ u : TernaLi m n i, F (giroTerna u).1.1 u.1.1 := by
  let e := equivGiroLi m n i
  have he := e.sum_comp (fun u => F u.1.1 (giroTerna u).1.1)
  change (∑ u : TernaLi m n i, F (giroTerna u).1.1 (giroTerna (giroTerna u)).1.1) = _ at he
  have h2 (u : TernaLi m n i) : giroTerna (giroTerna u) = u := giroTerna_involutivo u
  simpa only [h2] using he.symm

theorem simbolos_iff_rango (σ : Fin m → Equiv.Perm (Fin n)) (i v : Fin n) :
    v ∈ Simbolos σ i ↔ v ∈ Set.range (colLi σ i) := by
  simp [Simbolos, colLi, Set.mem_range]

theorem simbolos_giro_izq (hσ : EsLatino σ) (hsi : s ∈ Set.range (colLi σ i))
    (hs : s ∉ Set.range (colLi σ h)) :
    Simbolos (giroLi σ i h s) i = insert (extremoLi hσ i h hs) ((Simbolos σ i).erase s) := by
  let t := extremoLi hσ i h hs
  have ht := extremoLi_spec (i := i) hσ hs
  have hnt : t ∉ Set.range (colLi σ i) := ht.2
  have hst : s ≠ t := fun e => hnt (e ▸ hsi)
  have hsc : s ∈ Componente (colLi σ i) (colLi σ h) s := mem_componente.mpr (EqvGen.refl _)
  ext v
  simp only [mem_insert, mem_erase, simbolos_iff_rango, rango_giro_izq]
  change _ ↔ v = t ∨ _
  by_cases hv : v ∈ Componente (colLi σ i) (colLi σ h) s
  · have hg : v ∈ Set.range (colLi σ h) ↔ v ≠ s := by
      refine ⟨fun hvg e => hs (e ▸ hvg), fun hne => ?_⟩
      by_contra hn
      exact hne (unico_origen (colLi_inyectiva hσ h) hs hv hn)
    have hf : v ∈ Set.range (colLi σ i) ↔ v ≠ t := by
      refine ⟨fun hvf e => hnt (e ▸ hvf), fun hne => ?_⟩
      by_contra hn
      exact hne (extremoLi_unico hσ hs hv hn)
    by_cases evt : v = t
    · subst v
      simp [hv, hg, hst.symm]
    · simp [hv, hg, hf, evt]
  · have hvn : v ≠ s := fun e => hv (e.symm ▸ hsc)
    have hvt : v ≠ t := fun e => hv (e.symm ▸ ht.1)
    simp [hv, hvn, hvt]

private theorem real_card_inter (A B : Finset (Fin n)) :
    ((A ∩ B).card : ℝ) = ∑ v ∈ A, if v ∈ B then (1 : ℝ) else 0 := by
  have hn : (A ∩ B).card = ∑ v ∈ A, if v ∈ B then (1 : ℕ) else 0 := by
    simp only [← card_filter]
    congr 1
  exact_mod_cast hn

theorem codigo_giro_columnas :
    Codigo (giroLi σ i h s) i h = Codigo σ i h := by
  unfold Codigo
  congr 1
  ext v
  simp only [mem_inter, simbolos_iff_rango, rango_giro_izq, rango_giro_der]
  by_cases hc : v ∈ Componente (colLi σ i) (colLi σ h) s <;> simp [hc, and_comm]

/-- Al cambiar dos columnas, el codegrado con una tercera gana el indicador del
extremo final y pierde el indicador del origen. Para la columna intercambiada el cambio vale cero. -/
theorem cambio_codigo_giro (hσ : EsLatino σ) (hsi : s ∈ Set.range (colLi σ i))
    (hs : s ∉ Set.range (colLi σ h)) {j : Fin n} (hji : j ≠ i) :
    (Codigo (giroLi σ i h s) i j : ℝ) - Codigo σ i j =
      if h = j then 0 else
        (if extremoLi hσ i h hs ∈ Simbolos σ j then 1 else 0) -
        (if s ∈ Simbolos σ j then 1 else 0) := by
  classical
  by_cases eh : h = j
  · subst j; simp [codigo_giro_columnas]
  rw [if_neg eh]
  have hj : Simbolos (giroLi σ i h s) j = Simbolos σ j := by
    ext v
    simp only [simbolos_iff_rango, giro_otra_columna hji (Ne.symm eh)]
  have ht : extremoLi hσ i h hs ∉ (Simbolos σ i).erase s := by
    intro he
    exact (extremoLi_spec hσ hs).2 ((simbolos_iff_rango ..).mp (mem_erase.mp he).2)
  unfold Codigo
  rw [simbolos_giro_izq hσ hsi hs, hj, real_card_inter, real_card_inter, sum_insert ht,
    ← sum_erase_add (Simbolos σ i) (fun v => if v ∈ Simbolos σ j then (1 : ℝ) else 0)
        ((simbolos_iff_rango ..).mpr hsi)]
  ring

end Erdos725.Articulo1
