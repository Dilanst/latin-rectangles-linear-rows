import Erdos725Articulo1.Codegrados

open Finset Relation

namespace Erdos725.Articulo1

/-- Aristas dirigidas de dos columnas. Los vértices son los símbolos [li.tex:14-21]. -/
def Arco {m n : ℕ} (f g : Fin m → Fin n) (u v : Fin n) : Prop :=
  ∃ r, f r = u ∧ g r = v

/-- Componente de un origen al olvidar la orientación [li.tex:36-43]. -/
noncomputable def Componente {m n : ℕ} (f g : Fin m → Fin n) (s : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (EqvGen (Arco f g) s)

theorem mem_componente {m n : ℕ} {f g : Fin m → Fin n} {s v : Fin n} :
    v ∈ Componente f g s ↔ EqvGen (Arco f g) s v := by classical simp [Componente]

private theorem retroceso {m n : ℕ} {f g : Fin m → Fin n} (hg : Function.Injective g)
    {s u v : Fin n} (hs : s ∉ Set.range g) (h : ReflTransGen (Arco f g) s v)
    (e : Arco f g u v) : ReflTransGen (Arco f g) s u := by
  obtain rfl | ⟨w, path, t, hf, hh⟩ := h.cases_tail
  · exact (hs ⟨e.choose, e.choose_spec.2⟩).elim
  · obtain ⟨r, hu, hv⟩ := e
    have htr := hg (hh.trans hv.symm)
    simpa [← hu, ← hf, htr] using path

theorem componente_desde_origen {m n : ℕ} {f g : Fin m → Fin n} (hg : Function.Injective g)
    {s v : Fin n} (hs : s ∉ Set.range g) :
    v ∈ Componente f g s ↔ ReflTransGen (Arco f g) s v := by
  rw [mem_componente]
  constructor
  · intro h
    have he : ∀ {a b}, EqvGen (Arco f g) a b →
        (ReflTransGen (Arco f g) s a ↔ ReflTransGen (Arco f g) s b) := by
      intro a b hab
      induction hab with
      | rel a b e => exact ⟨fun p => p.tail e, fun p => retroceso hg hs p e⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (he h).mp ReflTransGen.refl
  · intro h
    induction h with
    | refl => exact EqvGen.refl _
    | tail _ e ih => exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ e)

theorem unico_origen {m n : ℕ} {f g : Fin m → Fin n} (hg : Function.Injective g)
    {s v : Fin n} (hs : s ∉ Set.range g) (hv : v ∈ Componente f g s) (hi : v ∉ Set.range g) :
    v = s := by
  obtain h | ⟨w, _, r, _, he⟩ := ((componente_desde_origen hg hs).mp hv).cases_tail
  · exact h
  · exact (hi ⟨r, he⟩).elim

theorem arista_en_componente {m n : ℕ} {f g : Fin m → Fin n} (s : Fin n) (r : Fin m) :
    f r ∈ Componente f g s ↔ g r ∈ Componente f g s := by
  simp only [mem_componente]
  have e : EqvGen (Arco f g) (f r) (g r) := EqvGen.rel _ _ ⟨r, rfl, rfl⟩
  exact ⟨fun h => EqvGen.trans _ _ _ h e, fun h => EqvGen.trans _ _ _ h (EqvGen.symm _ _ e)⟩

private theorem imagen_componente {m n : ℕ} (f : Fin m → Fin n) (C : Finset (Fin n)) :
    (univ.filter (fun r => f r ∈ C)).image f = C ∩ univ.image f := by
  ext v
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hr, r, rfl⟩
  · rintro ⟨hv, r, rfl⟩
    exact ⟨r, hv, rfl⟩

/-- Cada origen tiene un único extremo final en su componente [li.tex:14-18]. -/
theorem unico_fin {m n : ℕ} {f g : Fin m → Fin n} (hf : Function.Injective f) (hg : Function.Injective g)
    (s : Fin n) (hs : s ∉ Set.range g) : ∃! t, t ∈ Componente f g s ∧ t ∉ Set.range f := by
  classical
  let C := Componente f g s
  have h1 : C \ univ.image g = {s} := by
    ext v
    simp only [mem_sdiff, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h, hi⟩
      exact unico_origen hg hs h hi
    · rintro rfl
      exact ⟨mem_componente.mpr (EqvGen.refl _), hs⟩
  have h2 : univ.filter (fun r => f r ∈ C) = univ.filter (fun r => g r ∈ C) := by
    ext r
    simpa only [mem_filter, mem_univ, true_and] using (arista_en_componente (f := f) (g := g) s r)
  have hc : (C ∩ univ.image f).card = (C ∩ univ.image g).card := by
    rw [← imagen_componente, ← imagen_componente, card_image_of_injective _ hf,
      card_image_of_injective _ hg, h2]
  have ha := card_sdiff_add_card_inter C (univ.image f)
  have hb := card_sdiff_add_card_inter C (univ.image g)
  rw [h1, card_singleton] at hb
  have hone : (C \ univ.image f).card = 1 := by omega
  obtain ⟨t, ht⟩ := card_eq_one.mp hone
  have eqt (v : Fin n) : (v ∈ C ∧ v ∉ Set.range f) ↔ v = t := by
    have ha' : v ∈ C \ univ.image f ↔ v = t := by rw [ht, mem_singleton]
    simpa [Set.mem_range] using ha'
  exact ⟨t, (eqt t).mpr rfl, fun v hv => (eqt v).mp hv⟩

end Erdos725.Articulo1
