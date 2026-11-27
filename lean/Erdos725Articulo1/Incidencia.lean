import Erdos725Articulo1.LinealizacionMenor

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Matriz de la forma cuadrática de incidencia, con el modo de escala fijado
[ap_punto.tex:2–10,36–45; ap_delta.tex:6–10]. -/
noncomputable def hessianoAjustado {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.diagonal (fun i => ∑ j, masaBloque D i j)+masaBloque D+mediaSignada n

private theorem suma_masa_completa {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) (i : Fin n ⊕ Fin n) : ∑ j, masaBloque D i j=1 := by
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  cases i <;> simp [masaBloque,Fintype.sum_sum_type,hr,hc]

theorem hessiano_ajustado_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ doublyStochastic ℝ (Fin n)) :
    hessianoAjustado D=1+Propagador.simetrico D+mediaLineas n := by
  simp only [hessianoAjustado,suma_masa_completa hD,diagonal_one,add_assoc,simetrico_mas_media]

private theorem bloque_media_cero {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) : Propagador.simetrico D*mediaLineas n=0 := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  ext i j
  change ∑ t, Propagador.simetrico D i t*(1/(2*(n:ℝ)))=0
  rw [← sum_mul]
  cases i <;> simp [Propagador.simetrico,U,Fintype.sum_sum_type,sum_sub_distrib,hr,hc,hn0]

/-- Determinante del hessiano ajustado en el punto biestocástico [ap_delta.tex:25–33]. -/
theorem det_hessiano_ajustado {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) :
    (hessianoAjustado D).det=2*(1-(D-U n)ᵀ*(D-U n)).det := by
  let B := Propagador.simetrico D
  let P := mediaLineas n
  have hfac : (1+B)*(1+P)=1+B+P := by
    rw [mul_add,mul_one,add_mul,one_mul,show B*P=0 from bloque_media_cero hn hD,add_zero]
  let u : Fin n ⊕ Fin n → ℝ := fun _ => 1
  let v : Fin n ⊕ Fin n → ℝ := fun _ => 1/(2*n)
  have he : P=replicateCol Unit u*replicateRow Unit v := by ext i j; simp [P,mediaLineas,mul_apply,v,u]
  have hdetP : (1+P).det=2 := by
    rw [he,det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct,u,v,Fintype.card_sum]
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have heB : 1+B=Matrix.fromBlocks 1 (D-U n) (D-U n)ᵀ 1 := by
    ext i j
    cases i <;> cases j <;> simp [B,Propagador.simetrico,one_apply]
  rw [hessiano_ajustado_eq hD,← hfac,Matrix.det_mul,hdetP,heB,det_fromBlocks_one₁₁,mul_comm]

/-- Forma cuadrática de una matriz sobre las filas y las columnas. -/
noncomputable def formaLineas {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (z : ι → ℝ) :=
  ∑ i, ∑ j, z i*A i j*z j

private theorem forma_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (z : ι → ℝ) :
    formaLineas (A+B) z=formaLineas A z+formaLineas B z := by
  simp [formaLineas,mul_add,add_mul,sum_add_distrib]

private theorem forma_media {n : ℕ} (z : Fin n ⊕ Fin n → ℝ) :
    formaLineas (mediaLineas n) z = (∑ i, z i)^2/(2*n) := by
  simp only [formaLineas,mediaLineas,Matrix.of_apply,← mul_sum,← sum_mul]
  ring

theorem brecha_hessiano_ajustado {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {γ : ℝ} (hg : ‖D-U n‖ ≤ 1-γ)
    (z : Fin n ⊕ Fin n → ℝ) : γ*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado D) z := by
  let B := Propagador.simetrico D
  have h1 : formaLineas 1 z=∑ i, z i^2 := by simp [formaLineas,one_apply,mul_ite,ite_mul,sq]
  have hb : |formaLineas B z| ≤ (1-γ)*(∑ i, z i^2) := (forma_cuadratica_le_norma B z).trans
    (mul_le_mul_of_nonneg_right ((norma_bloque_simetrico _).trans hg) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hessiano_ajustado_eq hD,forma_add,forma_add,h1,forma_media]
  have hnon : 0≤(∑ i, z i)^2/(2*n) := by positivity
  change γ*(∑ i, z i^2) ≤ (∑ i, z i^2)+formaLineas B z+_
  linarith [(abs_le.mp hb).1]

private theorem forma_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a z : ι → ℝ) : formaLineas (Matrix.diagonal a) z=∑ i, a i*z i^2 := by
  simp [formaLineas,diagonal_apply,mul_ite,sq,mul_comm,mul_left_comm]

private theorem forma_signada {n : ℕ} (z : Fin n ⊕ Fin n → ℝ) :
    formaLineas (mediaSignada n) z = (∑ i, signoLinea i*z i)^2/(2*n) := by
  have ht (i j : Fin n ⊕ Fin n) : z i*mediaSignada n i j*z j =
      ((signoLinea i*z i)*(signoLinea j*z j))/(2*n) := by
    dsimp [mediaSignada]; ring
  simp only [formaLineas,ht,← sum_div,← mul_sum,← sum_mul,sq]

/-- La forma de incidencia es la suma de cuadrados de los dos potenciales de cada casilla,
más la contribución de la dirección de escala [ap_punto.tex:26–45]. -/
theorem forma_hessiano_casillas {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    formaLineas (hessianoAjustado D) z =
      (∑ i, ∑ j, D i j*(z (.inl i)+z (.inr j))^2) + (∑ i, signoLinea i*z i)^2/(2*n) := by
  simp only [hessianoAjustado,forma_add,forma_diagonal,forma_signada]
  congr 1
  have hdiag : (∑ i, (∑ j, masaBloque D i j)*z i^2) =
      (∑ i, ∑ j, D i j*z (.inl i)^2) + ∑ j, ∑ i, D i j*z (.inr j)^2 := by
    simp [Fintype.sum_sum_type,masaBloque,sum_mul]
  have hof : formaLineas (masaBloque D) z =
      (∑ i, ∑ j, z (.inl i)*D i j*z (.inr j)) + ∑ j, ∑ i, z (.inr j)*D i j*z (.inl i) := by
    simp [formaLineas,Fintype.sum_sum_type,masaBloque]
  rw [hdiag,hof,sum_comm (f := fun j i => D i j*z (.inr j)^2),
    sum_comm (f := fun j i => z (.inr j)*D i j*z (.inl i))]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Transferencia de la brecha a cualquier conjunto de pesos dominantes. -/
theorem brecha_hessiano_por_pesos {n : ℕ} {D T : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {γ a : ℝ} (hgap : ‖D-U n‖≤1-γ)
    (ha : 0≤a) (ha1 : a≤1) (ht : ∀ i j, a*D i j≤T i j)
    (z : Fin n ⊕ Fin n → ℝ) : a*γ*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado T) z := by
  have hh := mul_le_mul_of_nonneg_left (brecha_hessiano_ajustado hD hgap z) ha
  rw [← mul_assoc] at hh
  apply hh.trans
  rw [forma_hessiano_casillas,forma_hessiano_casillas,mul_add]
  apply add_le_add
  · simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ht i j) (sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_right ha1 (by positivity)).trans_eq (one_mul _)

end Erdos725.Articulo1

