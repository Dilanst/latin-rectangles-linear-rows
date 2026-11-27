import Erdos725Articulo1.GammaMenores

open Finset Matrix

namespace Erdos725.Articulo1

variable {K : ℕ}

private abbrev Parcial (I : Finset (Fin K)) := Σ V : Finset (Fin K), (↥I ≃ ↥V)

private noncomputable def restringe (I : Finset (Fin K)) (σ : Equiv.Perm (Fin K)) : Parcial I :=
  ⟨I.image σ, Equiv.ofBijective (fun i : ↥I => (⟨σ i,mem_image_of_mem σ i.property⟩ : ↥(I.image σ)))
    ⟨fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨i,hi,he⟩ := mem_image.mp y.property
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩⟩⟩

private theorem parcial_ext {I : Finset (Fin K)} (a b : Parcial I)
    (h : ∀ i : ↥I, (a.2 i).val = (b.2 i).val) : a=b := by
  rcases a with ⟨V,e⟩
  rcases b with ⟨V',e'⟩
  have hv : V=V' := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
      have he := (h i).symm.trans (congrArg Subtype.val hi)
      change (e' i).val = y at he
      rw [← he]
      exact (e' i).property
    · intro hy
      obtain ⟨i,hi⟩ := e'.surjective ⟨y,hy⟩
      have he := (h i).trans (congrArg Subtype.val hi)
      change (e i).val = y at he
      rw [← he]
      exact (e i).property
  subst V'
  congr 1
  exact Equiv.ext (fun i => Subtype.ext (h i))

private theorem restringe_iff {I : Finset (Fin K)} (σ : Equiv.Perm (Fin K)) (a : Parcial I) :
    restringe I σ = a ↔ ∀ j : ↥I, σ j = (a.2 j).val := by
  constructor
  · rintro rfl j
    rfl
  · intro h
    exact parcial_ext (restringe I σ) a (fun j => h j)

private theorem numero_extensiones {I : Finset (Fin K)} (a : Parcial I) :
    (univ.filter (fun σ : Equiv.Perm (Fin K) => restringe I σ = a)).card = (K-I.card).factorial := by
  classical
  let τ := a.2.extendSubtype
  have hτ (j : ↥I) : τ j = (a.2 j).val := a.2.extendSubtype_apply_of_mem j j.property
  calc
    _ = (permsOfFinset Iᶜ).card := by
      apply card_bij (fun σ _ => σ.trans τ.symm)
      · intro σ hσ
        rw [mem_perms_of_finset_iff]
        intro j hj
        rw [mem_compl]
        intro hI
        apply hj
        have he := (restringe_iff σ a).mp (mem_filter.mp hσ).2 ⟨j,hI⟩
        have he' := hτ ⟨j,hI⟩
        change τ.symm (σ j) = j
        rw [show σ j = τ j from he.trans he'.symm, τ.symm_apply_apply]
      · intro σ _ π _ h
        exact Equiv.ext (fun j => τ.symm.injective (congrArg (fun e : Equiv.Perm (Fin K) => e j) h))
      · intro π hπ
        refine ⟨π.trans τ,mem_filter.mpr ⟨mem_univ _,(restringe_iff _ _).mpr ?_⟩,?_⟩
        · intro j
          have hfix : π j = j := by
            by_contra hn
            exact (mem_compl.mp ((mem_perms_of_finset_iff.mp hπ) hn)) j.property
          change τ (π j) = _
          rw [hfix,hτ]
        · ext j
          simp
    _ = _ := by rw [card_perms_of_finset, card_compl, Fintype.card_fin]

/-- Para columnas I y filas V, el permanente del menor es la suma de los productos sobre
las biyecciones de I en V. Cuando los dos tamaños difieren, la suma es vacía. -/
noncomputable def permanenteMenor (b : Matrix (Fin K) (Fin K) ℝ) (I V : Finset (Fin K)) : ℝ :=
  ∑ e : ↥I ≃ ↥V, ∏ j : ↥I, b (e j).val j.val

/-- Identificación de cada coeficiente de F1 con una suma de permanentes de menores. -/
theorem sumaMenores_eq_permanentes (b : Matrix (Fin K) (Fin K) ℝ) (I : Finset (Fin K)) :
    sumaMenores b I = ∑ V : Finset (Fin K), permanenteMenor b I V := by
  classical
  let w := fun a : Parcial I => ∏ j : ↥I, b (a.2 j).val j.val
  have hw (σ : Equiv.Perm (Fin K)) : (∏ j ∈ I, b (σ j) j) = w (restringe I σ) := by
    exact (Finset.prod_coe_sort I (fun j => b (σ j) j)).symm
  have hfac : 0 < ((K-I.card).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold sumaMenores
  apply (div_eq_iff hfac.ne').mpr
  simp only [hw]
  calc
    _ = ∑ a : Parcial I, ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin K) => restringe I σ = a), w a := by
      symm
      exact sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _) w
    _ = (∑ a : Parcial I, w a) * (K-I.card).factorial := by
      simp only [sum_const, numero_extensiones, nsmul_eq_mul, ← mul_sum]
      ring
    _ = _ := by rw [Fintype.sum_sigma]; rfl

end Erdos725.Articulo1
