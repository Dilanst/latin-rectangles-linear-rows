import Erdos725Articulo1.DetSchurTorre
import Erdos725Articulo1.MasasDelta

open Finset Matrix
namespace Erdos725.Articulo1

/-- Los dos términos diagonales del bloque eliminado son las masas de las líneas, y
su entrada no diagonal es el peso de la casilla común. -/
theorem entradas_bloque_marcado {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :
    let A := bloqueMarcado D r c
    A false false=(∑ j, D r j) ∧ A true true=(∑ i, D i c) ∧ A false true=D r c ∧ A true false=D r c := by
  simp [bloqueMarcado,indiceMarcado,operadorIncidencia,masaBloque,Fintype.sum_sum_type]

theorem determinante_bloque_marcado {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :
    (bloqueMarcado D r c).det=(∑ j, D r j)*(∑ i, D i c)-(D r c)^2 := by
  obtain ⟨ha,hb,hc,hd⟩ := entradas_bloque_marcado D r c
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv,det_fin_two]
  change (bloqueMarcado D r c false false)*(bloqueMarcado D r c true true)-
    (bloqueMarcado D r c false true)*(bloqueMarcado D r c true false)=_
  rw [ha,hb,hc,hd,sq]

/-- En el régimen p≤1/4 la regularidad de sus masas garantiza la invertibilidad
del bloque eliminado y la positividad de su determinante. -/
theorem bloque_marcado_pos {n : ℕ} {p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin (n+1))) (hs : ∀ i j, p i j<1/2)
    (r c : Fin (n+1)) (hsmall : p r c≤1/4) : 0<(bloqueMarcado (p.map pesoTorre) r c).det := by
  obtain ⟨hpos,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  have hmass (i j : Fin (n+1)) : p i j≤pesoTorre (p i j) := pesos_torre_ge (hs i j)
  have h1 := sum_le_sum (s:=univ) (fun j _ => hmass r j)
  have h2 := sum_le_sum (s:=univ) (fun i _ => hmass i c)
  rw [hr] at h1
  rw [hc] at h2
  have hτ : pesoTorre (p r c)<1 := by
    apply (div_lt_one (by linarith [hs r c] : 0<1-2*p r c)).mpr
    nlinarith only [hsmall,sq_nonneg (p r c)]
  have hτ0 := (hpos r c).trans (hmass r c)
  rw [determinante_bloque_marcado]
  simp only [map_apply]
  have hprod := mul_le_mul h1 h2 (by norm_num : (0:ℝ)≤1) ((by norm_num : (0:ℝ)≤1).trans h1)
  nlinarith only [hprod,sq_lt_sq₀ hτ0 (by norm_num) |>.mpr hτ]

/-- Identidad física del término de traza de Schur al eliminar dos líneas
[parte_03.tex:66–80]. -/
theorem traza_schur_torre {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (r c : Fin (n+1)) (hA : IsUnit (bloqueMarcado D r c).det) (hG : IsUnit (hessianoAjustado D).det) :
    let i := indiceRetenido r c
    let G := (hessianoAjustado D)⁻¹
    (G.submatrix i i*correccionSchur D r c).trace =
      2/((n:ℝ)+1)-2+(∑ j, D r j)*G (.inl r) (.inl r)+(∑ j, D j c)*G (.inr c) (.inr c)+
      2*D r c*G (.inl r) (.inr c) := by
  let T := operadorIncidencia D
  let G := (hessianoAjustado D)⁻¹
  let j := indiceMarcado r c
  let i := indiceRetenido r c
  let P := mediaSignada (n+1)
  let A := bloqueMarcado D r c
  let F := G.submatrix j j
  have hone : (1 : Matrix (LineaT (n+1)) _ ℝ).submatrix j j=1 := by
    ext a b; cases a <;> cases b <;> simp [j,indiceMarcado]
  have hzero : (1 : Matrix (LineaT (n+1)) _ ℝ).submatrix j i=0 := by
    ext a b; cases a <;> cases b <;> simp [i,j,indiceMarcado,indiceRetenido,Fin.ne_succAbove]
  obtain ⟨hTG,hGT,hPT⟩ := producto_green_sin_modo (Nat.succ_pos n) D hG
  have h1 := congrArg (fun X => Matrix.submatrix X j i) hTG
  have h2 := congrArg (fun X => Matrix.submatrix X j j) hGT
  have h3 := congrArg (fun X => Matrix.submatrix X j j) hPT
  change (T*G).submatrix j i=(1-P).submatrix j i at h1
  change (G*T).submatrix j j=(1-P).submatrix j j at h2
  change (P*T).submatrix j j=(0:Matrix _ _ ℝ).submatrix j j at h3
  simp only [bloque_del_producto r c,submatrix_sub,Pi.sub_apply,hzero,zero_sub] at h1
  simp only [bloque_del_producto r c,submatrix_sub,Pi.sub_apply,hone] at h2
  rw [bloque_del_producto r c,submatrix_zero] at h3
  have h := traza_eliminacion_bloques A (T.submatrix j i) (T.submatrix i j) F (G.submatrix j i)
    (G.submatrix i i) (P.submatrix j j) (P.submatrix j i) hA h1 h2 h3
  have hp : (P.submatrix j j).trace=1/((n:ℝ)+1) := by
    simp [Matrix.trace,Matrix.diag,P,mediaSignada,j,indiceMarcado,signoLinea]
    ring
  have hsym : G (.inr c) (.inl r)=G (.inl r) (.inr c) :=
    congrArg (fun X : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ => X (.inl r) (.inr c)) (simetria_inversa_hessiano D)
  have hfa : (F*A).trace=(∑ t, D r t)*G (.inl r) (.inl r)+(∑ t, D t c)*G (.inr c) (.inr c)+
      2*D r c*G (.inl r) (.inr c) := by
    obtain ⟨h1,h2,h3,h4⟩ := entradas_bloque_marcado D r c
    simp only [Matrix.trace,diag_apply,mul_apply,Fintype.sum_bool,F,submatrix_apply,j,indiceMarcado,
      A,h1,h2,h3,h4,hsym]
    ring
  dsimp only
  change (G.submatrix i i*(T.submatrix i j*A⁻¹*T.submatrix j i)).trace=_
  rw [h,hp,hfa]
  simp; ring

end Erdos725.Articulo1

