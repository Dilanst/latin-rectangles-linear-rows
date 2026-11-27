import Erdos725Articulo1.WardInsercion

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def vectorCasilla {n : ℕ} (e : Fin n × Fin n) : LineaT n → ℝ :=
  Sum.elim (fun i => if i=e.1 then 1 else 0) (fun j => if j=e.2 then 1 else 0)

private theorem proyecta_torre {n : ℕ} (z : LineaT n → ℝ) (i : LineaT n) :
    (mediaSignada n *ᵥ z) i = signoLinea i*((signoLinea ⬝ᵥ z)/(2*n)) := by
  simp only [mulVec,dotProduct,mediaSignada,Matrix.of_apply,← mul_div_assoc,mul_sum,div_mul_eq_mul_div,mul_assoc]
  rw [sum_div]

private theorem accion_incidente {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : LineaT n → ℝ)
    (i : LineaT n) : (hessianoAjustado T *ᵥ z) i =
      (∑ j, masaBloque T i j * (z i+z j)) + signoLinea i*((signoLinea ⬝ᵥ z)/(2*n)) := by
  rw [hessianoAjustado,add_mulVec,add_mulVec]
  simp only [Pi.add_apply,proyecta_torre,mul_add,sum_add_distrib,← sum_mul]
  congr 2
  simp [mulVec,dotProduct,diagonal_apply,ite_mul]

/-- Identidad de Ward del Green real en las dos familias de líneas. -/
theorem ward_margenes_green {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det) (e : Fin n × Fin n) :
    (∀ i, (∑ j, pesoTorre (p i j)*greenCasillas p (i,j) e) = if i=e.1 then 1 else 0) ∧
    (∀ j, (∑ i, pesoTorre (p i j)*greenCasillas p (i,j) e) = if j=e.2 then 1 else 0) := by
  let T := p.map pesoTorre
  let A := hessianoAjustado T
  let z := A⁻¹ *ᵥ vectorCasilla e
  let q := (signoLinea ⬝ᵥ z)/(2*n)
  have hz : A *ᵥ z = vectorCasilla e := by
    dsimp only [z]
    rw [mulVec_mulVec,mul_nonsing_inv _ hdet,one_mulVec]
  have he (a : LineaT n) : z a = greenTorre p a (.inl e.1)+greenTorre p a (.inr e.2) := by
    simp [z,greenTorre,A,T,vectorCasilla,mulVec,dotProduct,Fintype.sum_sum_type,mul_ite]
  have hG (i j : Fin n) : z (.inl i)+z (.inr j) = greenCasillas p (i,j) e := by
    rw [he,he]; dsimp [greenCasillas]; ring
  let F (i j : Fin n) := pesoTorre (p i j)*greenCasillas p (i,j) e
  have hr (i : Fin n) : (∑ j, F i j)+q = if i=e.1 then 1 else 0 := by
    have H := congrFun hz (.inl i)
    rw [show (A *ᵥ z) (.inl i)=_ from accion_incidente T z (.inl i)] at H
    simpa [masaBloque,signoLinea,Fintype.sum_sum_type,hG,T,F,vectorCasilla,q] using H
  have hc (j : Fin n) : (∑ i, F i j)-q = if j=e.2 then 1 else 0 := by
    have H := congrFun hz (.inr j)
    rw [show (A *ᵥ z) (.inr j)=_ from accion_incidente T z (.inr j)] at H
    have hG' (i : Fin n) : z (.inr j)+z (.inl i)=greenCasillas p (i,j) e := (add_comm _ _).trans (hG i j)
    simpa [masaBloque,signoLinea,Fintype.sum_sum_type,hG',T,F,vectorCasilla,q,sub_eq_add_neg] using H
  have hrt := sum_congr (s₁:=univ) rfl (fun i _ => hr i)
  have hct := sum_congr (s₁:=univ) rfl (fun i _ => hc i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true] at hrt hct
  rw [sum_comm] at hct
  have hh : (n:ℝ)*q=0 := by linarith
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Fin.pos e.1).ne'
  have hq := (mul_eq_zero.mp hh).resolve_left hn
  simpa only [hq,add_zero,sub_zero,F] using And.intro hr hc

noncomputable def respuestaWard {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (f e : Fin n × Fin n) :=
  pesoTorre (p e.1 e.2)*(if f=e then 1 else 0) -
    pesoTorre (p e.1 e.2)*(pesoTorre (p f.1 f.2)*greenCasillas p f e)

/-- La variación lineal al marcar una casilla conserva todas las marginales. -/
theorem ward_respuesta_cero {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det) (e : Fin n × Fin n) :
    (∀ i, ∑ j, respuestaWard p (i,j) e=0) ∧ (∀ j, ∑ i, respuestaWard p (i,j) e=0) := by
  obtain ⟨hr,hc⟩ := ward_margenes_green p hdet e
  obtain ⟨r,c⟩ := e
  constructor
  · intro i
    simp only [respuestaWard,sum_sub_distrib,← mul_sum,hr]
    by_cases h : i=r <;> simp [Prod.mk.injEq,h]
  · intro j
    simp only [respuestaWard,sum_sub_distrib,← mul_sum,hc]
    by_cases h : j=c <;> simp [Prod.mk.injEq,h]

end Erdos725.Articulo1
