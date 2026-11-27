import Erdos725Articulo1.Caminos

open Finset Relation

namespace Erdos725.Articulo1

theorem componente_inversa {m n : ℕ} (f g : Fin m → Fin n) (s : Fin n) :
    Componente g f s = Componente f g s := by
  have flip {a b : Fin m → Fin n} {u v} (h : EqvGen (Arco a b) u v) : EqvGen (Arco b a) u v := by
    induction h with
    | rel x y he =>
      obtain ⟨r,hx,hy⟩ := he
      exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨r,hy,hx⟩)
    | refl => exact EqvGen.refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact EqvGen.trans _ _ _ ih ih'
  ext u
  simp only [mem_componente]
  exact ⟨flip,flip⟩

theorem componente_mismo {m n : ℕ} {f g : Fin m → Fin n} {s t : Fin n} (ht : t ∈ Componente f g s) :
    Componente f g t = Componente f g s := by
  ext v
  simp only [mem_componente] at ht ⊢
  exact ⟨fun h => EqvGen.trans _ _ _ ht h, fun h => EqvGen.trans _ _ _ (EqvGen.symm _ _ ht) h⟩

/-- El término final está en la imagen de g cuando el origen es activo. -/
theorem fin_activo {m n : ℕ} {f g : Fin m → Fin n} (hg : Function.Injective g)
    {s t : Fin n} (hs : s ∈ Set.range f) (hs' : s ∉ Set.range g)
    (ht : t ∈ Componente f g s) (ht' : t ∉ Set.range f) : t ∈ Set.range g := by
  by_contra h
  exact ht' ((unico_origen hg hs' ht h).symm ▸ hs)

def OrigenesLi {m n : ℕ} (f g : Fin m → Fin n) := {s // s ∈ Set.range f ∧ s ∉ Set.range g}

noncomputable def destinoLi {m n : ℕ} {f g : Fin m → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) (s : OrigenesLi f g) : OrigenesLi g f :=
  let t := (unico_fin hf hg s.val s.property.2).exists.choose
  let ht := (unico_fin hf hg s.val s.property.2).exists.choose_spec
  ⟨t, fin_activo hg s.property.1 s.property.2 ht.1 ht.2, ht.2⟩

theorem destino_mem {m n : ℕ} {f g : Fin m → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) (s : OrigenesLi f g) : (destinoLi hf hg s).val ∈ Componente f g s.val :=
  (unico_fin hf hg s.val s.property.2).exists.choose_spec.1

theorem destino_vuelta {m n : ℕ} {f g : Fin m → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) (s : OrigenesLi f g) : destinoLi hg hf (destinoLi hf hg s) = s := by
  apply Subtype.ext
  have ht := destino_mem hg hf (destinoLi hf hg s)
  rw [componente_inversa, componente_mismo (destino_mem hf hg s)] at ht
  exact unico_origen hg s.property.2 ht (destinoLi hg hf (destinoLi hf hg s)).property.2

/-- Cada extremo de llegada se cuenta una sola vez [li.tex:46-51]. -/
noncomputable def equivExtremos {m n : ℕ} {f g : Fin m → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) : OrigenesLi f g ≃ OrigenesLi g f where
  toFun := destinoLi hf hg
  invFun := destinoLi hg hf
  left_inv := destino_vuelta hf hg
  right_inv := destino_vuelta hg hf

end Erdos725.Articulo1
