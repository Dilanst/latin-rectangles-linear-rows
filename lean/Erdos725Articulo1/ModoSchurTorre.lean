import Erdos725Articulo1.DetSchurTorre

open Finset Matrix
namespace Erdos725.Articulo1

theorem simetria_operador_incidencia {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    (operadorIncidencia D)ᵀ=operadorIncidencia D := by
  have hb : (masaBloque D)ᵀ=masaBloque D := by ext i j; cases i <;> cases j <;> rfl
  simp [operadorIncidencia,hb]

theorem simetria_complemento_schur {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :
    (complementoSchur D r c)ᵀ=complementoSchur D r c := by
  simp only [complementoSchur,correccionSchur,bloqueMarcado,transpose_sub,transpose_mul,
    transpose_nonsing_inv,transpose_submatrix,simetria_operador_incidencia,Matrix.mul_assoc]

theorem proyector_modo_signado {n : ℕ} (hn : 0<n) :
    mediaSignada n*mediaSignada n=mediaSignada n ∧ (mediaSignada n)ᵀ=mediaSignada n := by
  let v : LineaT n → ℝ := signoLinea
  let w := (1/(2*(n:ℝ))) • v
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : mediaSignada n=vecMulVec v w := by ext i j; simp [v,w,mediaSignada,vecMulVec_apply]; ring
  have hw : w ⬝ᵥ v=1 := by simp [v,w,dotProduct,signoLinea,Fintype.sum_sum_type]; field_simp; ring
  constructor
  · rw [he,vecMulVec_mul_vecMulVec,hw,one_smul]
  · ext i j; simp [mediaSignada,mul_comm]

private theorem bloque_accion {n : ℕ} (r c : Fin (n+1)) (D : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ)
    (v : LineaT (n+1) → ℝ) {ι : Type*} (a : ι → LineaT (n+1)) :
    (D *ᵥ v) ∘ a = D.submatrix a (indiceMarcado r c) *ᵥ (v ∘ indiceMarcado r c)+
      D.submatrix a (indiceRetenido r c) *ᵥ (v ∘ indiceRetenido r c) := by
  ext t
  have h := (indicesSchur r c).sum_comp (fun s => D (a t) s*v s)
  rw [Fintype.sum_sum_type] at h
  exact h.symm

/-- El complemento de Schur y la perturbación P−T' anulan el modo fila menos columna.
La afirmación vale para todo peso retenido del menor [parte_03.tex:66–74]. -/
theorem modo_nulo_schur {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (r c : Fin (n+1)) (hA : IsUnit (bloqueMarcado D r c).det) :
    complementoSchur D r c *ᵥ signoLinea=0 := by
  let T := operadorIncidencia D
  let j := indiceMarcado r c
  let i := indiceRetenido r c
  let A := bloqueMarcado D r c
  let v : LineaT n → ℝ := signoLinea
  let u := signoLinea ∘ j
  have he : signoLinea ∘ i=v := by ext a; cases a <;> rfl
  have hz (a : LineaT (n+1)) : (T *ᵥ signoLinea) a=0 := congrFun (modo_nulo_incidencia D).1 a
  have heq1 : A *ᵥ u+T.submatrix j i *ᵥ v=0 := by
    have h := bloque_accion r c T signoLinea j
    change (T *ᵥ signoLinea) ∘ j=A *ᵥ u+T.submatrix j i *ᵥ (signoLinea ∘ i) at h
    rw [he] at h
    rw [← h]; ext a; exact hz _
  have heq2 : T.submatrix i j *ᵥ u+T.submatrix i i *ᵥ v=0 := by
    have h := bloque_accion r c T signoLinea i
    change (T *ᵥ signoLinea) ∘ i=T.submatrix i j *ᵥ u+T.submatrix i i *ᵥ (signoLinea ∘ i) at h
    rw [he] at h
    rw [← h]; ext a; exact hz _
  have hsol := congrArg (fun w => A⁻¹ *ᵥ w) heq1
  change A⁻¹ *ᵥ (A *ᵥ u+T.submatrix j i *ᵥ v)=A⁻¹ *ᵥ 0 at hsol
  rw [mulVec_add,mulVec_mulVec,nonsing_inv_mul A hA,one_mulVec,mulVec_zero] at hsol
  have hU : A⁻¹ *ᵥ (T.submatrix j i *ᵥ v)= -u := eq_neg_of_add_eq_zero_right hsol
  change (T.submatrix i i-T.submatrix i j*A⁻¹*T.submatrix j i) *ᵥ v=0
  rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,hU,mulVec_neg,sub_neg_eq_add,add_comm,heq2]

theorem proyector_schur_cero {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1))
    (hA : IsUnit (bloqueMarcado D r c).det) (E : Matrix (Fin n) (Fin n) ℝ) :
    let P := complementoSchur D r c
    let Q := mediaSignada n
    P*Q=0 ∧ Q*P=0 ∧ (P-operadorIncidencia E)*Q=0 ∧ Q*(P-operadorIncidencia E)=0 := by
  let P := complementoSchur D r c
  let Q := mediaSignada n
  let v : LineaT n → ℝ := signoLinea
  let w := (1/(2*(n:ℝ))) • v
  have he : Q=vecMulVec v w := by ext i j; simp [Q,v,w,mediaSignada,vecMulVec_apply]; ring
  have hP : P*Q=0 := by rw [he,mul_vecMulVec,show P *ᵥ v=0 from modo_nulo_schur D r c hA,zero_vecMulVec]
  have hE : operadorIncidencia E*Q=0 := by
    rw [he,mul_vecMulVec,show operadorIncidencia E *ᵥ v=0 from (modo_nulo_incidencia E).1,zero_vecMulVec]
  have hQ : Qᵀ=Q := by ext i j; simp [Q,mediaSignada,mul_comm]
  have ht := congrArg Matrix.transpose hP
  have hs := congrArg Matrix.transpose hE
  simp only [transpose_mul,hQ,show Pᵀ=P from simetria_complemento_schur D r c,transpose_zero] at ht
  simp only [transpose_mul,hQ,simetria_operador_incidencia,transpose_zero] at hs
  exact ⟨hP,ht,by rw [sub_mul,hP,hE,sub_self],by rw [mul_sub,ht,hs,sub_self]⟩

end Erdos725.Articulo1

