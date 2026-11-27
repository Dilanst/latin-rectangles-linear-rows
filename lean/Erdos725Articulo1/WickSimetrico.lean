import Erdos725Articulo1.WickDiagonal

open Finset MvPolynomial Matrix
namespace Erdos725.Articulo1.Diagramas

variable {ι κ : Type*} [Fintype κ]

noncomputable def formaW (u : κ → ℝ) : MvPolynomial κ ℝ := ∑ j, C (u j)*X j

noncomputable def direccionW (u : κ → ℝ) :
    Derivation ℝ (MvPolynomial κ ℝ) (MvPolynomial κ ℝ) := mkDerivation ℝ (fun j => C (u j))

private theorem deriv_forma (u v : κ → ℝ) :
    direccionW u (formaW v) = C (∑ j, v j*u j) := by
  classical
  unfold formaW
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  simp [direccionW,Derivation.leibniz]

private theorem promedio_forma (s t : κ → ℝ) (p : MvPolynomial κ ℝ) :
    wickDiagonal s (formaW t*p) = wickDiagonal s (direccionW (fun j => t j*s j) p) := by
  classical
  let u := fun j => t j*s j
  have hdir (q : MvPolynomial κ ℝ) : direccionW u q=∑ j, C (u j)*pderiv j q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [direccionW]
    | add p q hp hq => simp only [map_add,hp,hq,mul_add,sum_add_distrib]
    | mul_X p k hp =>
      simp only [Derivation.leibniz,smul_eq_mul,hp,mul_add,sum_add_distrib,mul_sum]
      simp [direccionW,pderiv_X,Pi.single_apply,mul_ite,ite_mul,mul_left_comm,mul_comm]
  rw [hdir,formaW,sum_mul,map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,wickDiagonal_stein,smul_eq_mul,smul_eq_mul]
  dsimp [u]; ring

private theorem direccion_subst (T : ι → κ → ℝ) (s : κ → ℝ) (A : ι → ι → ℝ)
    (h : ∀ a b, ∑ j, T b j*(T a j*s j)=A a b) (a : ι) (p : MvPolynomial ι ℝ) :
    direccionW (fun j => T a j*s j) (aeval (fun b => formaW (T b)) p) =
      aeval (fun b => formaW (T b)) (derivaFila A a p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [derivaFila,direccionW]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p b hp =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,deriv_forma,h,hp,map_add]
    simp [derivaFila]

/-- Una representación real con varianzas de ambos signos da un funcional de Wick
para toda matriz simétrica, incluidas las covarianzas no definidas positivas. -/
theorem existe_funcional_wick [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : Aᵀ=A) :
    ∃ L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ, L 1=1 ∧
      ∀ a q, L (X a*q) = L (derivaFila A a q) := by
  classical
  let s : ι ⊕ ι → ℝ := Sum.elim (fun _ => 1/4) (fun _ => -(1/4))
  let T (a : ι) : ι ⊕ ι → ℝ := Sum.elim (fun i => A a i+if a=i then 1 else 0)
    (fun i => A a i-if a=i then 1 else 0)
  have h (a b : ι) : ∑ j, T b j*(T a j*s j)=A a b := by
    rw [Fintype.sum_sum_type,← sum_add_distrib]
    have h1 (j : ι) :
        T b (.inl j)*(T a (.inl j)*s (.inl j))+T b (.inr j)*(T a (.inr j)*s (.inr j)) =
        (if a=j then A b j/2 else 0)+(if b=j then A a j/2 else 0) := by
      dsimp [T,s]; split_ifs <;> ring
    simp_rw [h1]
    rw [sum_add_distrib]
    have symm : A b a=A a b := congrFun (congrFun hA a) b
    simp [symm]
  let E := aeval (R:=ℝ) (fun b => formaW (T b))
  refine ⟨(wickDiagonal s).comp E.toLinearMap,?_,?_⟩
  · simp [E,wickDiagonal_uno]
  · intro a q
    change wickDiagonal s (E (X a*q)) = wickDiagonal s (E (derivaFila A a q))
    rw [map_mul]
    rw [show E (X a)=formaW (T a) from aeval_X _ _]
    rw [promedio_forma]
    exact congrArg (wickDiagonal s) (direccion_subst T s A h a q)

end Erdos725.Articulo1.Diagramas
