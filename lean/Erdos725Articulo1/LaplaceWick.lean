import Erdos725Articulo1.WickSimetrico
import Erdos725Articulo1.SustitucionWick

open Finset Matrix MvPolynomial

namespace Erdos725.Articulo1.Diagramas

set_option maxHeartbeats 800000

/-- Suma multilineal sobre las asignaciones biyectivas de dos tipos finitos. -/
noncomputable def sumaBiy {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (w : α → β → ℝ) : ℝ := ∑ e : α ≃ β, ∏ a, w a (e a)

theorem laplace_opcion {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (w : Option α → β → ℝ) :
    sumaBiy w = ∑ i, w none i * sumaBiy (fun a (b : {t : β // t ≠ i}) => w (some a) b) := by
  classical
  let f := fun e : Option α ≃ β => e none
  let E := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight (fun i => Equiv.optionSubtype i))
  unfold sumaBiy
  trans (∑ v : (i : β) × (α ≃ {t : β // t ≠ i}), ∏ a, w a ((E.symm v) a))
  · exact (E.symm.sum_comp (fun e : Option α ≃ β => ∏ a, w a (e a))).symm
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Fintype.prod_option]
  change w none (((Equiv.optionSubtype i).symm e).val none) *
    (∏ a, w (some a) (((Equiv.optionSubtype i).symm e).val (some a))) = _
  simp

private theorem producto_derivado {α ι : Type*} [DecidableEq α]
    (D : Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ)) (f : α → MvPolynomial ι ℝ) (s : Finset α) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) * ∏ j ∈ s.erase i, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,sum_insert ha,erase_insert ha,mul_sum]
    rw [add_comm, mul_comm _ (D (f a))]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hn : i ≠ a := fun h => ha (h ▸ hi)
    rw [erase_insert_of_ne hn.symm,prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

private theorem derivada_variables {α ι : Type*} [Fintype α] [DecidableEq α] (A : Matrix ι ι ℝ) (a : ι) (f : α → ι) :
    derivaFila A a (∏ i, X (f i)) =
      ∑ i, C (A a (f i)) * ∏ j : {t : α // t ≠ i}, X (f j) := by
  classical
  rw [producto_derivado]
  apply sum_congr rfl
  intro i _
  rw [show derivaFila A a (X (f i)) = C (A a (f i)) from mkDerivation_X _ _ _]
  congr 1
  rw [← Finset.prod_attach (univ.erase i)]
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun _ => by simp)) _ _ (fun _ => rfl)

private theorem cambia_dominio {α α' β : Type} [Fintype α] [Fintype α'] [Fintype β]
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] (E : α ≃ α') (w : α' → β → ℝ) :
    sumaBiy (fun i j => w (E i) j) = sumaBiy w := by
  apply Fintype.sum_equiv (E.equivCongr (Equiv.refl β)) _ _
  intro e
  exact (Fintype.prod_equiv E _ _ (by intro a; simp))

theorem momento_bipartito {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ)
    (L : MvPolynomial (Fin K ⊕ Fin K) ℝ →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (h : ∀ a P, L (X a * P) = L (derivaFila (bloque b) a P))
    (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (u : α → Fin K) (v : β → Fin K) :
    L ((∏ i, X (Sum.inr (u i))) * ∏ j, X (Sum.inl (v j))) = sumaBiy (fun i j => b (v j) (u i)) := by
  let P (t : Type) [Fintype t] : Prop := ∀ [DecidableEq t] (u : t → Fin K)
    (s : Type) [Fintype s] [DecidableEq s] (v : s → Fin K),
    L ((∏ i, X (Sum.inr (u i))) * ∏ j, X (Sum.inl (v j))) = sumaBiy (fun i j => b (v j) (u i))
  suffices hh : P α from hh u β v
  apply Fintype.induction_empty_option (P:=P)
  · intro a a' ia' E ih dec u' s is ds v'
    letI : Fintype a := Fintype.ofEquiv a' E.symm
    letI : DecidableEq a := Classical.decEq _
    have hh := ih (u' ∘ E) s v'
    rw [← cambia_dominio E (fun i j => b (v' j) (u' i))]
    convert hh using 2
    congr 1
    exact (E.prod_comp (fun i => X (Sum.inr (u' i)) : a' → MvPolynomial (Fin K ⊕ Fin K) ℝ)).symm
  · intro _ u' s is ds v'
    rw [Finset.prod_of_isEmpty,one_mul]
    cases isEmpty_or_nonempty s with
    | inl he =>
      letI := he
      letI : Unique (PEmpty.{1} ≃ s) := ⟨⟨Equiv.equivOfIsEmpty _ _⟩,fun e => Equiv.ext (fun i => i.elim)⟩
      simp [sumaBiy,h1]
    | inr hn =>
      obtain ⟨a⟩ := hn
      haveI : IsEmpty (PEmpty.{1} ≃ s) := ⟨fun e => (e.symm a).elim⟩
      simp only [sumaBiy,Finset.sum_of_isEmpty]
      rw [← mul_prod_erase univ (fun j => X (Sum.inl (v' j))) (mem_univ a),h]
      rw [producto_derivado]
      simp [derivaFila,bloque]
  · intro a ia ih dec u' s is ds v'
    letI : DecidableEq a := Classical.decEq _
    rw [Fintype.prod_option,mul_assoc,h,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      derivada_variables,derivada_variables]
    simp only [bloque,fromBlocks_apply₂₂,zero_apply,map_zero,zero_mul,sum_const_zero,
      mul_zero,add_zero,fromBlocks_apply₂₁,transpose_apply,mul_sum,map_sum]
    trans ∑ i, b (v' i) (u' none) * sumaBiy (fun a (t : {t : s // t ≠ i}) => b (v' t) (u' (some a)))
    swap
    · convert (laplace_opcion (fun i j => b (v' j) (u' i))).symm using 1
      congr 1
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc, mul_comm _ (C _), mul_assoc,← smul_eq_C_mul,map_smul,smul_eq_mul]
    rw [ih (fun i => u' (some i)) _ (fun y : {t : s // t ≠ j} => v' y)]

end Erdos725.Articulo1.Diagramas
