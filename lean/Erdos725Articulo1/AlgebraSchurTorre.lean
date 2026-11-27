import Erdos725Articulo1.GreenInsercion
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Finset Matrix
namespace Erdos725.Articulo1

/-- Cambio de la dirección que fija el modo nulo de una matriz. El multiplicador
del determinante distingue las dimensiones del padre y del menor. -/
theorem cambio_modo_nulo {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ)
    (v w u l : ι → ℝ) (hTv : T *ᵥ v=0) (hwT : w ᵥ* T=0) (hvw : w ⬝ᵥ v=1) :
    (T+vecMulVec u l).det=(w ⬝ᵥ u)*(T+vecMulVec v w).det*(l ⬝ᵥ v) := by
  let L := 1+vecMulVec (u-v) w
  let R := 1+vecMulVec v (l-w)
  have hL : L*(T+vecMulVec v w)=T+vecMulVec u w := by
    rw [show L=1+vecMulVec (u-v) w from rfl,add_mul,one_mul,mul_add,vecMulVec_mul _ _ T,
      hwT,vecMulVec_zero,zero_add,vecMulVec_mul_vecMulVec,hvw,one_smul,sub_vecMulVec]
    abel
  have hR : (T+vecMulVec u w)*R=T+vecMulVec u l := by
    rw [show R=1+vecMulVec v (l-w) from rfl,mul_add,mul_one,add_mul,mul_vecMulVec T,
      hTv,zero_vecMulVec,zero_add,vecMulVec_mul_vecMulVec,hvw,one_smul,vecMulVec_sub]
    abel
  have hrank (a b : ι → ℝ) : (1+vecMulVec a b).det=1+b ⬝ᵥ a := by
    have he : vecMulVec a b=replicateCol Unit a*replicateRow Unit b := by
      ext i j; simp [mul_apply,vecMulVec_apply]
    rw [he,det_one_add_replicateCol_mul_replicateRow]
  have hDL : L.det=w ⬝ᵥ u := by rw [show L=1+vecMulVec (u-v) w from rfl,hrank,dotProduct_sub,hvw]; ring
  have hDR : R.det=l ⬝ᵥ v := by rw [show R=1+vecMulVec v (l-w) from rfl,hrank,sub_dotProduct,hvw]; ring
  rw [← hR,← hL,Matrix.det_mul,Matrix.det_mul,hDL,hDR]

/-- Traza del término de Schur a partir de las dos ecuaciones de Green en bloques y de
la anulación del modo nulo en el hessiano de incidencia [parte_03.tex:76–80]. -/
theorem traza_eliminacion_bloques {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    (A : Matrix J J ℝ) (B : Matrix J I ℝ) (C : Matrix I J ℝ)
    (F : Matrix J J ℝ) (H : Matrix J I ℝ) (V : Matrix I I ℝ) (N : Matrix J J ℝ) (U : Matrix J I ℝ)
    (hA : IsUnit A.det) (h1 : A*H+B*V= -U) (h2 : F*A+H*C=1-N) (h3 : N*A+U*C=0) :
    (V*(C*A⁻¹*B)).trace=2*N.trace-(Fintype.card J:ℝ)+(F*A).trace := by
  have hl := nonsing_inv_mul A hA
  have hr := mul_nonsing_inv A hA
  have h := congrArg (fun X : Matrix J I ℝ => X*C) h1
  change (A*H+B*V)*C=(-U)*C at h
  rw [Matrix.add_mul,Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_assoc] at h
  have he : B*(V*C)=N*A-A+A*N+A*(F*A) := by
    rw [show H*C=1-N-F*A by rw [← h2]; abel,mul_sub,mul_sub,mul_one] at h
    have hh : -(U*C)=N*A := (eq_neg_of_add_eq_zero_left h3).symm
    rw [hh] at h
    rw [show B*(V*C)=N*A-(A-A*N-A*(F*A)) by rw [← h]; abel]
    abel
  have he' := congrArg (fun X : Matrix J J ℝ => A⁻¹*X) he
  simp only [mul_add,mul_sub,← Matrix.mul_assoc,hl,one_mul] at he'
  have ht := congrArg Matrix.trace he'
  simp only [trace_add,trace_sub] at ht
  have hn : (A⁻¹*N*A).trace=N.trace := by rw [trace_mul_comm,← Matrix.mul_assoc,hr,one_mul]
  rw [hn] at ht
  have htrace : (V*(C*A⁻¹*B)).trace=(A⁻¹*B*V*C).trace := by
    rw [trace_mul_comm V]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm C,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [htrace,ht]
  simp [Matrix.trace_one]; ring

end Erdos725.Articulo1

