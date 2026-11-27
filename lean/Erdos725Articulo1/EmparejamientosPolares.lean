import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1

variable {α β J : Type*} [Fintype α] [Fintype β] [Fintype J] [DecidableEq J]

noncomputable def multiplicidadPolar (f : α → J) (l : J) : ℕ := Fintype.card {i // f i=l}

private def porFibra (f : α→J) (g : β→J) (e : α ≃ β) (h : ∀i, g (e i)=f i) (l : J) :
    {i // f i=l} ≃ {j // g j=l} where
  toFun i := ⟨e i,(h i).trans i.property⟩
  invFun j := ⟨e.symm j,by rw [← h, e.apply_symm_apply]; exact j.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

private def equivalenciaPorFibras (f : α→J) (g : β→J) :
    {e : α ≃ β // ∀ i, g (e i)=f i} ≃ (∀ l, {i // f i=l} ≃ {j // g j=l}) where
  toFun e := porFibra f g e.val e.property
  invFun u := ⟨Equiv.ofFiberEquiv u,Equiv.ofFiberEquiv_map u⟩
  left_inv _ := Subtype.ext (Equiv.ext (fun _ => rfl))
  right_inv u := by
    funext l
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

/-- Número de biyecciones que respetan los índices de las coordenadas. -/
theorem numero_emparejamientos_polares [DecidableEq α] [DecidableEq β] (f : α→J) (g : β→J) :
    Fintype.card {e : α ≃ β // ∀ i, g (e i)=f i} =
      if multiplicidadPolar f=multiplicidadPolar g then ∏ l, (multiplicidadPolar f l).factorial else 0 := by
  classical
  split_ifs with h
  · rw [Fintype.card_congr (equivalenciaPorFibras f g),Fintype.card_pi]
    apply prod_congr rfl
    intro l _
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrFun h l))
  · apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun e => h (funext (fun l => Fintype.card_congr (porFibra f g e.val e.property l)))⟩

theorem producto_por_multiplicidades {T : Type*} [CommMonoid T] (f : α→J) (z : J→T) :
    (∏ i, z (f i)) = ∏ l, (z l)^multiplicidadPolar f l := by
  classical
  rw [← (Equiv.sigmaFiberEquiv f).prod_comp (fun i => z (f i)),Fintype.prod_sigma]
  apply prod_congr rfl
  intro l _
  change (∏ i : {i // f i=l}, z (f i)) = _
  calc
    _ = ∏ _i : {i // f i=l}, z l := prod_congr rfl (fun i _ => congrArg z i.property)
    _ = _ := by simp [multiplicidadPolar]

end Erdos725.Articulo1
