import Erdos725Articulo1.DeltaIncidencia

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {n : ℕ}

noncomputable def margenesDelta (f : Fin n→Fin n→ℝ) : Fin n ⊕ Fin n→ℝ :=
  Sum.elim (fun i => ∑ j, f i j) (fun j => ∑ i, f i j)

theorem suma_margenes_delta (f : Fin n→Fin n→ℝ) (z : Fin n ⊕ Fin n→ℝ) :
    sumaCeldas (fun i j => f i j*aditivoTorre z i j)=margenesDelta f ⬝ᵥ z := by
  simp only [sumaCeldas,aditivoTorre,mul_add,sum_add_distrib,dotProduct,Fintype.sum_sum_type,margenesDelta,Sum.elim_inl,Sum.elim_inr]
  rw [sum_comm (f:=fun i j => f i j*z (.inr j))]
  simp [sum_mul]

theorem margenes_producto_bW (b : Matrix (Fin n) (Fin n) ℝ) :
    margenesDelta (fun i j => b i j*(b*CoefResidual.G b) i j)=-(CoefResidual.K b).diag := by
  have htr : bᵀ*(b*CoefResidual.G b)=CoefResidual.Der b := (Matrix.mul_assoc ..).symm
  ext a
  cases a with
  | inl i => simp only [margenesDelta,Sum.elim_inl,Pi.neg_apply,Matrix.diag_apply,CoefResidual.K,
      fromBlocks_apply₁₁,Matrix.neg_apply,neg_neg,CoefResidual.Izq,Matrix.mul_apply,Matrix.transpose_apply]
             apply sum_congr rfl
             intro j _
             ring
  | inr j =>
    have h := congrFun (congrFun htr j) j
    simpa only [margenesDelta,Sum.elim_inr,Pi.neg_apply,Matrix.diag_apply,CoefResidual.K,fromBlocks_apply₂₂,
      Matrix.neg_apply,neg_neg,Matrix.mul_apply,Matrix.transpose_apply] using h

theorem sumas_p_torre (b : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, (-(CoefResidual.K b).diag) (.inl i))=(CoefResidual.Der b).trace ∧
      (∑ j, (-(CoefResidual.K b).diag) (.inr j))=(CoefResidual.Der b).trace := by
  simp only [Pi.neg_apply,Matrix.diag_apply,CoefResidual.K,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
    Matrix.neg_apply,neg_neg]
  constructor
  · change (CoefResidual.Izq b).trace=(CoefResidual.Der b).trace
    unfold CoefResidual.Izq CoefResidual.Der CoefResidual.B
    rw [Matrix.trace_mul_comm (b*CoefResidual.G b) bᵀ,← Matrix.mul_assoc]
  · rfl

theorem margenes_W_torre (b : Matrix (Fin n) (Fin n) ℝ) (hr : ‖b‖<1)
    (hf : ∀i, ∑j,b i j=0) (hc : ∀j, ∑i,b i j=0) : margenesDelta (b*CoefResidual.G b)=0 := by
  let u : Fin n→ℝ := fun _ => 1
  have hbu : b*ᵥu=0 := by ext i; simpa [u,mulVec,dotProduct] using hf i
  have hBu : CoefResidual.B b*ᵥu=0 := by rw [CoefResidual.B,← mulVec_mulVec,hbu,mulVec_zero]
  have h1 : (1-CoefResidual.B b)*ᵥu=u := by rw [sub_mulVec,one_mulVec,hBu,sub_zero]
  have hG : CoefResidual.G b*ᵥu=u := calc
    _ = CoefResidual.G b*ᵥ((1-CoefResidual.B b)*ᵥu) := by rw [h1]
    _ = _ := by
      rw [mulVec_mulVec,show CoefResidual.G b*(1-CoefResidual.B b)=1 from
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos b hr).ne'),one_mulVec]
  have hW : (b*CoefResidual.G b)*ᵥu=0 := by rw [← mulVec_mulVec,hG,hbu]
  ext a
  cases a with
  | inl i => simpa [margenesDelta,mulVec,dotProduct,u] using congrFun hW i
  | inr j =>
    change (∑ i, (b*CoefResidual.G b) i j)=0
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp [← sum_mul,hc]

theorem mixto_de_lineas (D : Matrix (Fin n) (Fin n) ℝ) (hD : D∈doublyStochastic ℝ (Fin n))
    (z p : Fin n ⊕ Fin n→ℝ) :
    sumaCeldas (fun i j => D i j*aditivoTorre z i j*aditivoTorre p i j)=
      z ⬝ᵥ p+z ⬝ᵥ (Propagador.simetrico D *ᵥ p)+
      ((∑ i,z (.inl i))*(∑ j,p (.inr j))+(∑ j,z (.inr j))*(∑ i,p (.inl i)))/n := by
  obtain ⟨_,hf,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  let b := D-U n
  have hx (i j : Fin n) : D i j*aditivoTorre z i j*aditivoTorre p i j =
      D i j*(z (.inl i)*p (.inl i))+D i j*(z (.inr j)*p (.inr j))+
      z (.inl i)*(b i j*p (.inr j))+z (.inr j)*(b i j*p (.inl i))+
      (z (.inl i)*p (.inr j)+z (.inr j)*p (.inl i))/n := by
    simp only [b,Matrix.sub_apply,U,Matrix.of_apply,aditivoTorre]
    ring
  simp only [sumaCeldas,hx,sum_add_distrib,dotProduct,mulVec,Fintype.sum_sum_type,Propagador.simetrico,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,
    zero_mul,sum_const_zero,zero_add,add_zero,Matrix.transpose_apply]
  rw [sum_comm (f:=fun i j => D i j*(z (.inr j)*p (.inr j)))]
  simp only [← sum_mul,hf,hc,one_mul]
  rw [sum_comm (f:=fun i j => z (.inr j)*(b i j*p (.inl i)))]
  simp only [← mul_sum,← sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun i j => z (.inr j)*p (.inl i))]
  simp only [← mul_sum,← sum_mul,b]
  ring

end Erdos725.Articulo1
