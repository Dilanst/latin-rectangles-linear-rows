import Erdos725Articulo1.WardInsercion

open Finset Matrix
namespace Erdos725.Articulo1

def retenida {k : ℕ} (e : Fin (k+1) × Fin (k+1)) (a : Fin k × Fin k) :=
  (e.1.succAbove a.1,e.2.succAbove a.2)

private theorem suma_recorte {k : ℕ} (e : Fin (k+1) × Fin (k+1)) (F : Fin (k+1)×Fin (k+1)→ℝ) :
    (∑ i, ∑ j, F (i,j)) = (∑ j, F (e.1,j))+(∑ i, F (e.1.succAbove i,e.2))+(∑ i, ∑ j, F (retenida e (i,j))) := by
  rw [Fin.sum_univ_succAbove (fun i => ∑ j, F (i,j)) e.1]
  simp_rw [Fin.sum_univ_succAbove (fun j => F (e.1.succAbove _,j)) e.2]
  rw [sum_add_distrib,add_assoc]; rfl

private theorem abs_retenidas {k : ℕ} (e : Fin (k+1) × Fin (k+1)) (G : Fin (k+1)×Fin (k+1)→ℝ) :
    (∑ i, ∑ j, |G (retenida e (i,j))|) ≤ ∑ i, ∑ j, |G (i,j)| := by
  rw [suma_recorte e (fun a => |G a|)]
  linarith only [sum_nonneg (s:=univ) (fun j _ => abs_nonneg (G (e.1,j))),
    sum_nonneg (s:=univ) (fun i _ => abs_nonneg (G (e.1.succAbove i,e.2)))]

theorem mayorantes_contraccion {n : ℕ} (hn : 0<n) (a : Fin n × Fin n) (G : Fin n× Fin n→ℝ) {B : ℝ}
    (hG : ∀ f, |G f|≤coincidencias a f+B/n) :
    ((∑ i, ∑ j, |G (i,j)|)≤(n:ℝ)*(2+B)) ∧
    (∀ r, r≠a.1 → (∑ j, |G (r,j)|)≤1+B) ∧
    (∀ c, c≠a.2 → (∑ i, |G (i,c)|)≤1+B) := by
  have h0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hi (i : Fin n) : (∑ _ : Fin n, (if a.1=i then 1 else 0 : ℝ))=if a.1=i then (n:ℝ) else 0 := by
    by_cases h : a.1=i <;> simp [h]
  refine ⟨?_,?_,?_⟩
  · apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hG (i,j)))).trans_eq
    simp only [coincidencias,sum_add_distrib,hi]
    simp; field_simp; ring
  · intro r hr
    apply (sum_le_sum (fun j _ => hG (r,j))).trans_eq
    simp [coincidencias,hr.symm,sum_add_distrib]; field_simp
  · intro c hc
    apply (sum_le_sum (fun i _ => hG (i,c))).trans_eq
    simp [coincidencias,hc.symm,sum_add_distrib]; field_simp

/-- Cambio de la contracción doble de Ward. La fila y la columna eliminadas sólo
contienen una incidencia cada una con la casilla observada. -/
theorem cambio_contraccion_ward {k : ℕ} (e : Fin (k+1) × Fin (k+1)) (a : Fin k × Fin k)
    (T E G : Fin (k+1)×Fin (k+1)→ℝ) (T' E' G' : Fin k×Fin k→ℝ) {B : ℝ} (hB : 0≤B)
    (hG : ∀ f, |G f|≤coincidencias (retenida e a) f+B/(k+1:ℕ))
    (hT : ∀ f, |T f|≤B/(k+1:ℕ)) (hE : ∀ f, |E f|≤B/(k+1:ℕ))
    (hT' : ∀ f, |T' f|≤B/(k+1:ℕ)) (hE' : ∀ f, |E' f|≤B/(k+1:ℕ))
    (hdt : ∀ f, |T' f-T (retenida e f)|≤B/((k+1:ℕ):ℝ)^2)
    (hde : ∀ f, |E' f-E (retenida e f)|≤B/((k+1:ℕ):ℝ)^2)
    (hdg : ∀ f, |G' f-G (retenida e f)|≤B/((k+1:ℕ):ℝ)^2) :
    let N := ((k+1:ℕ):ℝ)
    let S := ∑ i, ∑ j, T (i,j)*E (i,j)*G (i,j)
    let S' := ∑ i, ∑ j, T' (i,j)*E' (i,j)*G' (i,j)
    |S|≤B^2*(2+B)/N ∧ |S'-S|≤(2*B^2*(2+B)+B^3+2*B^2*(1+B))/N^2 := by
  let N := ((k+1:ℕ):ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  let P f := T f*E f*G f
  let Q f := T' f*E' f*G' f
  have hGin := mayorantes_contraccion (Nat.zero_lt_succ k) (retenida e a) G hG
  have hbase (f) : |P f|≤(B/N)^2*|G f| := by
    rw [show P f=T f*E f*G f from rfl,abs_mul,abs_mul,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hT _) (hE _) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have hdiff (f) : |Q f-P (retenida e f)|≤(2*B^2/N^3)*|G (retenida e f)|+B^3/N^4 := by
    let u := retenida e f
    rw [show Q f-P (retenida e f)=(T' f-T u)*E u*G u+T' f*(E' f-E u)*G u+T' f*E' f*(G' f-G u) by dsimp [Q,P,u]; ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul (hdt f) (hE u) (abs_nonneg _) (by positivity)) (abs_nonneg (G u))
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul (hT' f) (hde f) (abs_nonneg _) (by positivity)) (abs_nonneg (G u))
    have h₃ := mul_le_mul (mul_le_mul (hT' f) (hE' f) (abs_nonneg _) (by positivity)) (hdg f) (abs_nonneg _) (by positivity)
    change _≤(2*B^2/N^3)*|G u|+B^3/N^4
    change _≤(B/N^2)*(B/N)*|G u| at h₁
    change _≤(B/N)*(B/N^2)*|G u| at h₂
    change _≤(B/N)*(B/N)*(B/N^2) at h₃
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)
  have hsum (F : Fin k×Fin k→ℝ) : |∑ i, ∑ j, F (i,j)|≤∑ i, ∑ j, |F (i,j)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
  have hfull : |∑ i, ∑ j, P (i,j)|≤B^2*(2+B)/N := by
    apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)).trans ?_)
    apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hbase (i,j)))).trans
    simp only [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hGin.1 (sq_nonneg _)).trans_eq (by change (B/N)^2*(N*(2+B))=_; field_simp)
  have hret : |(∑ i, ∑ j, Q (i,j))-(∑ i, ∑ j, P (retenida e (i,j)))|≤(2*B^2*(2+B)+B^3)/N^2 := by
    simp only [← sum_sub_distrib]
    apply (hsum (fun f => Q f-P (retenida e f))).trans ((sum_le_sum (fun i _ => sum_le_sum (fun j _ => hdiff (i,j)))).trans ?_)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hGa : ∑ i, ∑ j, |G (retenida e (i,j))|≤N*(2+B) := (abs_retenidas e G).trans hGin.1
    have hk : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
    calc
      _ ≤ (2*B^2/N^3)*(N*(2+B))+N*(N*(B^3/N^4)) := by gcongr
      _ = _ := by field_simp
  have hr := hGin.2.1 e.1 (Fin.succAbove_ne _ _).symm
  have hc := hGin.2.2 e.2 (Fin.succAbove_ne _ _).symm
  have hrow : |∑ j, P (e.1,j)|≤(B/N)^2*(1+B) := by
    apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hbase (e.1,j))).trans ?_)
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)
  have hcol : |∑ i, P (e.1.succAbove i,e.2)|≤(B/N)^2*(1+B) := by
    apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hbase (e.1.succAbove i,e.2))).trans ?_)
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h := Fin.sum_univ_succAbove (fun i => |G (i,e.2)|) e.1
    linarith only [h,hc,abs_nonneg (G (e.1,e.2))]
  refine ⟨hfull,?_⟩
  change |(∑ i, ∑ j, Q (i,j))-(∑ i, ∑ j, P (i,j))|≤_
  rw [suma_recorte e P]
  rw [show (∑ i, ∑ j, Q (i,j))-((∑ j, P (e.1,j))+(∑ i, P (e.1.succAbove i,e.2))+(∑ i, ∑ j, P (retenida e (i,j)))) =
    ((∑ i, ∑ j, Q (i,j))-(∑ i, ∑ j, P (retenida e (i,j))))-(∑ j, P (e.1,j))-(∑ i, P (e.1.succAbove i,e.2)) by ring]
  apply (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  apply (add_le_add (add_le_add hret hrow) hcol).trans_eq
  change _=(2*B^2*(2+B)+B^3+2*B^2*(1+B))/N^2
  ring

end Erdos725.Articulo1
