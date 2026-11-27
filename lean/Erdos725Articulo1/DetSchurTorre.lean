import Erdos725Articulo1.AlgebraSchurTorre
import Erdos725Articulo1.IndicesSchurTorre

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def bloqueMarcado {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :=
  (operadorIncidencia D).submatrix (indiceMarcado r c) (indiceMarcado r c)

noncomputable def correccionSchur {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :=
  let T := operadorIncidencia D
  let j := indiceMarcado r c
  let i := indiceRetenido r c
  T.submatrix i j*(bloqueMarcado D r c)⁻¹*T.submatrix j i

noncomputable def complementoSchur {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :=
  (operadorIncidencia D).submatrix (indiceRetenido r c) (indiceRetenido r c)-correccionSchur D r c

/-- Factor k/(k−1) del determinante ajustado para el borrado de la fila r y la columna c.
La matriz D contiene los pesos hessianos τ [parte_03.tex:61–78]. -/
theorem determinante_schur_torre {n : ℕ} (hn : 0<n) (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (r c : Fin (n+1)) (hA : IsUnit (bloqueMarcado D r c).det) :
    (hessianoAjustado D).det=((n:ℝ)+1)/n*(bloqueMarcado D r c).det*
      (complementoSchur D r c+mediaSignada n).det := by
  let T := operadorIncidencia D
  let v : LineaT (n+1) → ℝ := signoLinea
  let w := (1/(2*((n:ℝ)+1))) • v
  let u : LineaT (n+1) → ℝ := Sum.elim (fun i => if i=r then 0 else 1) (fun j => if j=c then 0 else -1)
  let l := (1/(2*(n:ℝ))) • u
  let A := bloqueMarcado D r c
  let j := indiceMarcado r c
  let i := indiceRetenido r c
  let e := indicesSchur r c
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : (0:ℝ)<n+1 := by positivity
  have hwv : w ⬝ᵥ v=1 := by
    simp [w,v,dotProduct,signoLinea,Fintype.sum_sum_type]; field_simp; ring
  have hwu : w ⬝ᵥ u=(n:ℝ)/(n+1) := by
    simp only [w,v,u,dotProduct,signoLinea,Fintype.sum_sum_type,Pi.smul_apply,
      Sum.elim_inl,Sum.elim_inr,smul_eq_mul,mul_one,mul_neg]
    rw [Fin.sum_univ_succAbove _ r,Fin.sum_univ_succAbove _ c]
    simp [Fin.succAbove_ne]; ring
  have hlv : l ⬝ᵥ v=1 := by
    simp only [l,v,u,dotProduct,signoLinea,Fintype.sum_sum_type,Pi.smul_apply,Sum.elim_inl,Sum.elim_inr,
      smul_eq_mul,mul_one,mul_neg]
    rw [Fin.sum_univ_succAbove _ r,Fin.sum_univ_succAbove _ c]
    simp [Fin.succAbove_ne]; field_simp; ring
  have he : hessianoAjustado D=T+vecMulVec v w := by
    change T+mediaSignada (n+1)=_
    congr 1; ext a b; simp [mediaSignada,v,w,vecMulVec_apply]; field_simp
  obtain ⟨hTv,hvT⟩ := modo_nulo_incidencia D
  have hwt : w ᵥ* T=0 := by simp only [w,smul_vecMul,show v ᵥ* T=0 from hvT,smul_zero]
  have hdet := cambio_modo_nulo T v w u l hTv hwt hwv
  rw [hwu,hlv,mul_one,← he] at hdet
  have hj (a : Bool) : u (j a)=0 := by cases a <;> simp [u,j,indiceMarcado]
  have hi (a : LineaT n) : u (i a)=signoLinea a := by cases a <;> simp [u,i,indiceRetenido,signoLinea,Fin.succAbove_ne]
  have hmat : (T+vecMulVec u l).submatrix e e=
      fromBlocks A (T.submatrix j i) (T.submatrix i j) (T.submatrix i i+mediaSignada n) := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b => change T (j a) (j b)+u (j a)*l (j b)=T (j a) (j b); rw [hj,zero_mul,add_zero]
      | inr b => change T (j a) (i b)+u (j a)*l (i b)=T (j a) (i b); rw [hj,zero_mul,add_zero]
    | inr a =>
      cases b with
      | inl b =>
        change T (i a) (j b)+u (i a)*((1/(2*(n:ℝ)))*u (j b))=T (i a) (j b)
        rw [hj,mul_zero,mul_zero,add_zero]
      | inr b =>
        change T (i a) (i b)+u (i a)*((1/(2*(n:ℝ)))*u (i b))=T (i a) (i b)+signoLinea a*signoLinea b/(2*n)
        rw [hi,hi]; ring
  have hsub := congrArg Matrix.det hmat
  rw [Matrix.det_submatrix_equiv_self] at hsub
  letI : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).mpr hA).invertible
  rw [det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv] at hsub
  have hS : T.submatrix i i+mediaSignada n-T.submatrix i j*A⁻¹*T.submatrix j i=complementoSchur D r c+mediaSignada n := by
    change _=T.submatrix i i-T.submatrix i j*A⁻¹*T.submatrix j i+_; abel
  rw [hS,hdet] at hsub
  change _ = (n+1)/(n:ℝ)*A.det*_
  field_simp at hsub ⊢
  nlinarith only [hsub]

end Erdos725.Articulo1

