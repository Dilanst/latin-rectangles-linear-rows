import Erdos725Articulo1.PrefactorSchurTorre

open Finset Matrix
namespace Erdos725.Articulo1

private theorem proyecta_columnas_retenidas {n : ℕ} (hn : 0<n) (r c : Fin (n+1)) {ι : Type*}
    (a : ι → LineaT (n+1)) :
    (mediaSignada (n+1)).submatrix a (indiceRetenido r c)*(1-mediaSignada n)=0 := by
  let v : LineaT n → ℝ := signoLinea
  let L := (mediaSignada (n+1)).submatrix a (indiceRetenido r c)
  let f := fun u => signoLinea (a u)/(2*((n:ℝ)+1))
  have hL : L=vecMulVec f v := by
    ext i j
    have hb : signoLinea (indiceRetenido r c j)=v j := by cases j <;> rfl
    simp only [L,f,submatrix_apply,mediaSignada,of_apply,Nat.cast_add,Nat.cast_one,vecMulVec_apply,hb]
    ring
  have hv : v ᵥ* mediaSignada n=v := by
    ext i
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    cases i <;> simp [v,vecMul,dotProduct,signoLinea,mediaSignada,Fintype.sum_sum_type] <;> field_simp <;> ring
  change L*(1-mediaSignada n)=0
  rw [Matrix.mul_sub,Matrix.mul_one,hL,vecMulVec_mul,hv,sub_self]

/-- El inverso sobre el complemento ortogonal del modo nulo es la compresión del Green
del padre entre dos proyecciones. La identidad usa los bloques físicos retenidos
[parte_03.tex:65–80]. -/
theorem green_schur_comprimido {n : ℕ} (hn : 0<n) (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (r c : Fin (n+1)) (hA : IsUnit (bloqueMarcado D r c).det) (hG : IsUnit (hessianoAjustado D).det) :
    let i := indiceRetenido r c
    let G := (hessianoAjustado D)⁻¹
    let Z := 1-mediaSignada n
    inversaSchur D r c=Z*G.submatrix i i*Z := by
  let T := operadorIncidencia D
  let G := (hessianoAjustado D)⁻¹
  let j := indiceMarcado r c
  let i := indiceRetenido r c
  let Q := mediaSignada n
  let Z := 1-Q
  let A := bloqueMarcado D r c
  let B := T.submatrix j i
  let C := T.submatrix i j
  let O := T.submatrix i i
  let V := G.submatrix i i
  let H := G.submatrix j i
  let L := (mediaSignada (n+1)).submatrix j i
  let N := (mediaSignada (n+1)).submatrix i i
  let P := complementoSchur D r c
  have hzero : (1 : Matrix (LineaT (n+1)) _ ℝ).submatrix j i=0 := by
    ext a b; cases a <;> cases b <;> simp [i,j,indiceMarcado,indiceRetenido,Fin.ne_succAbove]
  have hone : (1 : Matrix (LineaT (n+1)) _ ℝ).submatrix i i=1 := by
    have hi : Function.Injective i := fun a b h => Sum.inr_injective (α:=Bool) ((indicesSchur r c).injective (a₁:=.inr a) (a₂:=.inr b) h)
    ext a b; simp [one_apply,hi.eq_iff]
  have hTG := (producto_green_sin_modo (Nat.succ_pos n) D hG).1
  have he (a : LineaT n → LineaT (n+1)) := congrArg (fun X => Matrix.submatrix X a i) hTG
  have h1 := congrArg (fun X => Matrix.submatrix X j i) hTG
  have h2 := he i
  change (T*G).submatrix j i=(1-mediaSignada (n+1)).submatrix j i at h1
  change (T*G).submatrix i i=(1-mediaSignada (n+1)).submatrix i i at h2
  simp only [bloque_del_producto r c,submatrix_sub,Pi.sub_apply,hzero,zero_sub] at h1
  simp only [bloque_del_producto r c,submatrix_sub,Pi.sub_apply,hone] at h2
  change A*H+B*V= -L at h1
  change C*H+O*V=1-N at h2
  have hL := congrArg (fun X : Matrix Bool (LineaT n) ℝ => C*A⁻¹*X) h1
  change C*A⁻¹*(A*H+B*V)=C*A⁻¹*(-L) at hL
  rw [Matrix.mul_add,← Matrix.mul_assoc (C*A⁻¹) A,Matrix.mul_assoc C A⁻¹ A,
    nonsing_inv_mul A hA,Matrix.mul_one,Matrix.mul_neg] at hL
  have hPV : P*V=1-N+C*A⁻¹*L := by
    change (O-C*A⁻¹*B)*V=_
    rw [Matrix.sub_mul,Matrix.mul_assoc (C*A⁻¹) B V]
    rw [show O*V=1-N-C*H by rw [← h2]; abel,show C*A⁻¹*(B*V)= -(C*A⁻¹*L)-C*H by rw [← hL]; abel]
    abel
  have hNZ : N*Z=0 := proyecta_columnas_retenidas hn r c i
  have hLZ : L*Z=0 := proyecta_columnas_retenidas hn r c j
  have hPVZ : P*V*Z=Z := by rw [hPV,add_mul,sub_mul,hNZ,one_mul,sub_zero,Matrix.mul_assoc (C*A⁻¹),hLZ,Matrix.mul_zero,add_zero]
  have hPQ := (proyector_schur_cero D r c hA (0:Matrix (Fin n) (Fin n) ℝ)).1
  have hQ2 : Q*Q=Q := (proyector_modo_signado hn).1
  have hQZ : Q*Z=0 := by dsimp only [Z]; rw [mul_sub,mul_one,hQ2,sub_self]
  have hPZ : (P+Q)*Z=P := by rw [add_mul,hQZ,add_zero,show Z=1-Q from rfl,mul_sub,mul_one,hPQ,sub_zero]
  have hS : (P+Q)⁻¹=Z*V*Z+Q := by
    apply Matrix.inv_eq_right_inv
    rw [mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hPZ,hPVZ,add_mul,hPQ,hQ2,zero_add,sub_add_cancel]
  dsimp only
  change (P+Q)⁻¹-Q=Z*V*Z
  rw [hS,add_sub_cancel_right]

theorem traza_green_schur {n : ℕ} (hn : 0<n) (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (r c : Fin (n+1)) (hA : IsUnit (bloqueMarcado D r c).det) (hG : IsUnit (hessianoAjustado D).det)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    let i := indiceRetenido r c
    let W := complementoSchur D r c-operadorIncidencia Y
    (inversaSchur D r c*W).trace=(((hessianoAjustado D)⁻¹).submatrix i i*W).trace := by
  let W := complementoSchur D r c-operadorIncidencia Y
  let Q := mediaSignada n
  let Z := 1-Q
  let V := ((hessianoAjustado D)⁻¹).submatrix (indiceRetenido r c) (indiceRetenido r c)
  have ⟨_,_,hW,hQ⟩ := proyector_schur_cero D r c hA Y
  have hWZ : W*Z=W := by change W*(1-Q)=_; rw [mul_sub,mul_one,hW,sub_zero]
  have hZW : Z*W=W := by change (1-Q)*W=_; rw [sub_mul,one_mul,hQ,sub_zero]
  dsimp only
  rw [green_schur_comprimido hn D r c hA hG]
  change (Z*V*Z*W).trace=(V*W).trace
  rw [Matrix.mul_assoc (Z*V),hZW,Matrix.mul_assoc,trace_mul_comm Z,Matrix.mul_assoc,hWZ]

end Erdos725.Articulo1

