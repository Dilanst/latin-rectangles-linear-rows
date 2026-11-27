import Erdos725Articulo1.ContraccionesDelta

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {n : ℕ}

noncomputable def ponderaDelta (D : Matrix (Fin n) (Fin n) ℝ) (f : Fin n→Fin n→ℝ) :=
  sumaCeldas fun i j => D i j*f i j

theorem ponderaDelta_suma (D : Matrix (Fin n) (Fin n) ℝ) (f g : Fin n→Fin n→ℝ) :
    ponderaDelta D (fun i j => f i j+g i j)=ponderaDelta D f+ponderaDelta D g := by
  simp [ponderaDelta,sumaCeldas,mul_add,sum_add_distrib]

theorem ponderaDelta_escalar (D : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (f : Fin n→Fin n→ℝ) :
    ponderaDelta D (fun i j => c*f i j)=c*ponderaDelta D f := by
  simp [ponderaDelta,sumaCeldas,mul_left_comm,mul_sum]

theorem margen_ponderado_delta (D : Matrix (Fin n) (Fin n) ℝ) (f : Fin n→Fin n→ℝ)
    (hf : margenesDelta f=0) :
    margenesDelta (fun i j => D i j*f i j)=margenesDelta (fun i j => (D-U n) i j*f i j) := by
  have hv (i j) : D i j*f i j=(D-U n) i j*f i j+(1/(n:ℝ))*f i j := by simp [U]; ring
  ext a
  cases a with
  | inl a =>
    have h : (∑ j,f a j)=0 := congrFun hf (.inl a)
    simp [margenesDelta,hv,sum_add_distrib,← mul_sum,h]
  | inr a =>
    have h : (∑ i,f i a)=0 := congrFun hf (.inr a)
    simp [margenesDelta,hv,sum_add_distrib,← mul_sum,h]

theorem suma_ponderada_aditiva (D : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n→Fin n→ℝ) (z : Fin n ⊕ Fin n→ℝ) :
    ponderaDelta D (fun i j => f i j*aditivoTorre z i j)=
      margenesDelta (fun i j => D i j*f i j) ⬝ᵥ z := by
  simpa only [ponderaDelta,mul_assoc] using suma_margenes_delta (fun i j => D i j*f i j) z

theorem suma_de_margen_delta (f : Fin n→Fin n→ℝ) :
    sumaCeldas f=∑ i, margenesDelta f (.inl i) := rfl

theorem centrado_momentos_delta (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) :
    let b := D-U n
    let W := b*CoefResidual.G b
    let d := Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag (bᵀ*b))
    let p := -(CoefResidual.K b).diag
    let τ := (bᵀ*b).trace
    let t := (CoefResidual.Der b).trace
    margenesDelta b=0 ∧ margenesDelta W=0 ∧
      margenesDelta (fun i j => D i j*b i j)=d ∧ margenesDelta (fun i j => D i j*W i j)=p ∧
      sumaCeldas (fun i j => b i j^2)=τ ∧ sumaCeldas (fun i j => b i j*W i j)=t ∧
      ponderaDelta D b=τ ∧ ponderaDelta D W=t := by
  let b := D-U n
  let W := b*CoefResidual.G b
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hbF (i) : ∑ j,b i j=0 := by simp [b,U,sum_sub_distrib,hr,hn']
  have hbC (j) : ∑ i,b i j=0 := by simp [b,U,sum_sub_distrib,hc,hn']
  have hb : margenesDelta b=0 := by ext a; cases a <;> simp [margenesDelta,hbF,hbC]
  have hW := margenes_W_torre b hg hbF hbC
  have hB : margenesDelta (fun i j => b i j*b i j)=Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag (bᵀ*b)) := by
    ext a; cases a <;> simp [margenesDelta,Matrix.mul_apply]
  have hBW := margenes_producto_bW b
  have hd := (margen_ponderado_delta D b hb).trans hB
  have hp := (margen_ponderado_delta D W hW).trans hBW
  have hsum : ∑ i, (b*bᵀ) i i=(bᵀ*b).trace := Matrix.trace_mul_comm b bᵀ
  have h2 : sumaCeldas (fun i j => b i j^2)=(bᵀ*b).trace := by
    simp only [sq,suma_de_margen_delta,hB,Sum.elim_inl,Matrix.diag_apply]
    exact hsum
  have hT := (sumas_p_torre b).1
  have hbW : sumaCeldas (fun i j => b i j*W i j)=(CoefResidual.Der b).trace := by
    rw [suma_de_margen_delta,hBW,hT]
  have hDb : ponderaDelta D b=(bᵀ*b).trace := by rw [ponderaDelta,suma_de_margen_delta,hd]; exact hsum
  have hDW : ponderaDelta D W=(CoefResidual.Der b).trace := by rw [ponderaDelta,suma_de_margen_delta,hp,hT]
  exact ⟨hb,hW,hd,hp,h2,hbW,hDb,hDW⟩

theorem pondera_mixto_bW (D : Matrix (Fin n) (Fin n) ℝ) :
    let b := D-U n
    let W := b*CoefResidual.G b
    ponderaDelta D (fun i j => b i j*W i j)=
      sumaCeldas (fun i j => b i j^2*W i j)+(1/(n:ℝ))*sumaCeldas (fun i j => b i j*W i j) := by
  dsimp only
  simp only [ponderaDelta,sumaCeldas,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply,U,Matrix.of_apply]
  ring

end Erdos725.Articulo1
