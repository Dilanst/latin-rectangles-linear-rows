import Erdos725Articulo1.CoefClaseGeneral
import Erdos725Articulo1.Incidencia

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem forma_simetrica {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (ha : Aᵀ=A)
    (u v : ι → ℝ) : u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec,← vecMul_transpose,ha]

noncomputable def terminoCuadratico {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (v : ι → ℝ) :=
  -(3/4)*(v ⬝ᵥ v) + (v ⬝ᵥ (K *ᵥ v))/2

noncomputable def terminoCorreccion {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) (z d p : ι → ℝ) :=
  -(z ⬝ᵥ z)/2 - (z ⬝ᵥ (S *ᵥ z))/2 + (z ⬝ᵥ p)/2 -
    (z ⬝ᵥ (S *ᵥ p))/2 + d ⬝ᵥ p - (d ⬝ᵥ d)/4

/-- Cancelación cuadrática completa de la proposición A.12 para vectores arbitrarios,
escrita en la suma de los espacios de filas y columnas [ap_identidad.tex:38–77]. -/
theorem cancelacion_cuadratica_torre {ι : Type*} [Fintype ι]
    (K S : Matrix ι ι ℝ) (hK : Kᵀ=K) (hS : Sᵀ=S) (d p z : ι → ℝ)
    (hKd : K *ᵥ d=d-z) (hSz : S *ᵥ z=d-z) :
    terminoCuadratico K p + terminoCorreccion S z d p = terminoCuadratico K (p-d) := by
  simp only [terminoCuadratico,terminoCorreccion,mulVec_sub,sub_dotProduct,dotProduct_sub]
  rw [forma_simetrica S hS z p,hSz,hKd,forma_simetrica K hK d p,hKd]
  simp only [sub_dotProduct,dotProduct_sub]
  rw [dotProduct_comm d p,dotProduct_comm z p,dotProduct_comm z d]
  ring

noncomputable def sumaCeldas {n : ℕ} (f : Fin n → Fin n → ℝ) := ∑ i, ∑ j, f i j

private theorem cubicos_torre {n : ℕ} (b W : Matrix (Fin n) (Fin n) ℝ) :
    (2/3)*sumaCeldas (fun i j => W i j^3)+(4/3)*sumaCeldas (fun i j => b i j^3)-
      2*sumaCeldas (fun i j => b i j^2*W i j) =
      2*sumaCeldas (fun i j => b i j*(W i j-b i j)^2)+(2/3)*sumaCeldas (fun i j => (W i j-b i j)^3) := by
  simp only [sumaCeldas,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Expresión matricial del coeficiente de torres (F₂ de A.10) [ap_formas.tex:32–37]. -/
noncomputable def phiTorre {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let b := D-U n
  let B := CoefResidual.B b
  let G := CoefResidual.G b
  let K := CoefResidual.K b
  let d := Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag B)
  let p := -(Matrix.diag K)
  let t1 := (B*G).trace
  let j0 := t1-B.trace
  let W := b*G
  let Y := W-b
  (B^2*G^2).trace+j0^2/2-(3/2)*j0 +
    n*(terminoCuadratico K (p-d) -
      (sumaCeldas (fun i j => CoefResidual.Izq b i j^3)+sumaCeldas (fun i j => CoefResidual.Der b i j^3))/3 +
      2*sumaCeldas (fun i j => b i j*Y i j^2)+(2/3)*sumaCeldas (fun i j => Y i j^3)) - 1/12

/-- Forma matricial de δ₁* de A.10(c) [ap_formas.tex:37–44]. -/
noncomputable def deltaTorreMatriz {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let b := D-U n
  let B := CoefResidual.B b
  let G := CoefResidual.G b
  let K := CoefResidual.K b
  let S := Propagador.simetrico D
  let d := Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag B)
  let p := -(Matrix.diag K)
  let z := (1-K) *ᵥ d
  let τ := B.trace
  let t1 := (B*G).trace
  (-1/12:ℝ)+(3/2)*τ+τ^2/2-2*t1-τ*t1+
    n*( (4/3)*sumaCeldas (fun i j => b i j^3) - 2*sumaCeldas (fun i j => b i j^2*(b*G) i j) +
      terminoCorreccion S z d p)

private theorem contraccion_cubos {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, CoefResidual.K b i j^3) =
      -(sumaCeldas (fun i j => CoefResidual.Izq b i j^3)+sumaCeldas (fun i j => CoefResidual.Der b i j^3))+
        2*sumaCeldas (fun i j => (b*CoefResidual.G b) i j^3) := by
  simp only [Fintype.sum_sum_type,CoefResidual.K,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.neg_apply,Matrix.transpose_apply,Odd.neg_pow (by decide : Odd 3),
    sum_neg_distrib,sum_add_distrib,sumaCeldas]
  rw [sum_comm (f:=fun j i => (b*CoefResidual.G b) i j^3)]
  ring

private theorem contraccion_cuadratica {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) :
    -(3/4)*(∑ i, K i i^2) + (∑ i, ∑ j, K i i*K i j*K j j/2) =
      terminoCuadratico K (-(Matrix.diag K)) := by
  simp only [terminoCuadratico,dotProduct,mulVec,Pi.neg_apply,Matrix.diag_apply,mul_sum,← sum_div]
  simp only [neg_mul,mul_neg,neg_neg,sq,mul_assoc]

set_option maxHeartbeats 800000 in
/-- Identidad exacta de los tres coeficientes en forma matricial, para cualquier matriz real
con brecha estricta [ap_identidad.tex:23–77]. -/
theorem identidad_torre_matricial {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hr : ‖D-U n‖<1) :
    fe D+deltaTorreMatriz D=phiTorre D := by
  let b := D-U n
  let B := CoefResidual.B b
  let G := CoefResidual.G b
  let K := CoefResidual.K b
  let S := Propagador.simetrico D
  let d := Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag B)
  let p := -(Matrix.diag K)
  let z := (1-K) *ᵥ d
  let W := b*G
  have hform : S*(1+S)⁻¹ = K := CoefResidual.forma_bloques b hr
  have hu : IsUnit (1+S) := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => rw [show S=0 from Subsingleton.elim _ _,add_zero]; exact isUnit_one
    | inr h =>
      have hn : ‖-S‖<1 := by rw [norm_neg]; exact (norma_bloque_simetrico _).trans_lt hr
      simpa using (show IsUnit (1- -S) from (Units.oneSub (-S) hn).isUnit)
  have hi := Matrix.mul_nonsing_inv (1+S) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hres : (1+S)⁻¹=1-K := by rw [add_mul,one_mul,hform] at hi; exact eq_sub_of_add_eq hi
  have hK : Kᵀ=K := by
    have hrs : K=1-(1+S)⁻¹ := by rw [hres]; abel
    rw [hrs,transpose_sub,transpose_one,Matrix.transpose_nonsing_inv,transpose_add,transpose_one,
      show Sᵀ=S from Propagador.simetria D]
  have hd : K *ᵥ d=d-z := by dsimp only [z]; rw [sub_mulVec,one_mulVec]; abel
  have hs : S *ᵥ z = d-z := by
    have hh : (1+S) *ᵥ z=d := by
      dsimp only [z]
      rw [← hres,mulVec_mulVec,hi,one_mulVec]
    rw [add_mulVec,one_mulVec] at hh
    exact eq_sub_of_add_eq' hh
  have hq := cancelacion_cuadratica_torre K S hK (Propagador.simetria D) d p z hd hs
  have hcu := cubicos_torre b W
  have hcube := contraccion_cubos b
  have hqq := contraccion_cuadratica K
  change -(3/4)*(∑ i, K i i^2)+(∑ i, ∑ j, K i i*K i j*K j j/2)=terminoCuadratico K p at hqq
  unfold fe
  change (n:ℝ)*(-(3/4)*(∑ i, (S*(1+S)⁻¹) i i^2)+
    (∑ i, ∑ j, ((S*(1+S)⁻¹) i i*(S*(1+S)⁻¹) i j*(S*(1+S)⁻¹) j j/2+(S*(1+S)⁻¹) i j^3/3)))+
    ((B*G).trace+2*(B^2*G^2).trace+(B*G).trace^2)/2+deltaTorreMatriz D = phiTorre D
  rw [hform]
  have hdiv : (∑ i, ∑ j, K i j^3/3)=(∑ i, ∑ j, K i j^3)/3 := by simp only [sum_div]
  simp only [sum_add_distrib,hdiv]
  change (n:ℝ)*(_+((∑ i, ∑ j, K i i*K i j*K j j/2)+(∑ i, ∑ j, K i j^3)/3))+_+_=_
  rw [← add_assoc,hqq]
  change (∑ i, ∑ j, K i j^3) = -(sumaCeldas (fun i j => CoefResidual.Izq b i j^3)+
    sumaCeldas (fun i j => CoefResidual.Der b i j^3))+2*sumaCeldas (fun i j => W i j^3) at hcube
  rw [hcube]
  dsimp only [phiTorre,deltaTorreMatriz,Matrix.sub_apply]
  change _+((-1/12:ℝ)+(3/2)*B.trace+B.trace^2/2-2*(B*G).trace-B.trace*(B*G).trace+
    n*((4/3)*sumaCeldas (fun i j => b i j^3)-2*sumaCeldas (fun i j => b i j^2*W i j)+terminoCorreccion S z d p))=
    (B^2*G^2).trace+((B*G).trace-B.trace)^2/2-(3/2)*((B*G).trace-B.trace)+
    n*(terminoCuadratico K (p-d)-(sumaCeldas (fun i j => CoefResidual.Izq b i j^3)+sumaCeldas (fun i j => CoefResidual.Der b i j^3))/3+
      2*sumaCeldas (fun i j => b i j*(W i j-b i j)^2)+(2/3)*sumaCeldas (fun i j => (W i j-b i j)^3))-1/12
  linear_combination (n:ℝ)*hq+(n:ℝ)*hcu

end Erdos725.Articulo1

