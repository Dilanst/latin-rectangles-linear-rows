import Erdos725Articulo1.SumaCambioWard
import Erdos725Articulo1.WardEscalar

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def escalaWard (x : ℝ) := (1-x)/(2*(1-2*x))
abbrev valorSitio {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (a : Fin n × Fin n) := p a.1 a.2

structure DatosCambioWard {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1)) (B : ℝ) : Prop where
  peso : ∀ a, |pesoTorre (valorSitio p a)|≤B/(k+1:ℕ)
  pesoHijo : ∀ a, |pesoTorre (valorSitio q a)|≤B/(k+1:ℕ)
  variaPeso : ∀ a, |pesoTorre (valorSitio q a)-pesoTorre (valorSitio p (retenida e a))|≤B/((k+1:ℕ):ℝ)^2
  eps : ∀ a, |errorWard p a|≤B/(k+1:ℕ)
  epsHijo : ∀ a, |errorWard q a|≤B/(k+1:ℕ)
  variaEps : ∀ a, |errorWard q a-errorWard p (retenida e a)|≤B/((k+1:ℕ):ℝ)^2
  green : ∀ a f, |greenCasillas p (retenida e a) f|≤coincidencias (retenida e a) f+B/(k+1:ℕ)
  variaGreen : ∀ a f, |greenCasillas q a f-greenCasillas p (retenida e a) (retenida e f)|≤B/((k+1:ℕ):ℝ)^2
  escala : ∀ a, |escalaWard (valorSitio q a)|≤1
  variaEscala : ∀ a, |escalaWard (valorSitio q a)-escalaWard (valorSitio p (retenida e a))|≤B/((k+1:ℕ):ℝ)^2

noncomputable def constanteCambioWard (B : ℝ) :=
  (2*B^2*(2+B)+B^3+2*B^2*(1+B)+B)+B*(B^2*(2+B)+B)

theorem cambio_ward_desde_datos {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1)) {B : ℝ} (hB : 0≤B)
    (h : DatosCambioWard p q e B) (a : Fin k × Fin k) :
    |correccionWard q a-correccionWard p (retenida e a)|≤constanteCambioWard B/((k+1:ℕ):ℝ)^2 := by
  let N := ((k+1:ℕ):ℝ)
  let f := retenida e a
  let S := ∑ i, ∑ j, pesoTorre (p i j)*errorWard p (i,j)*greenCasillas p f (i,j)
  let Q := ∑ i, ∑ j, pesoTorre (q i j)*errorWard q (i,j)*greenCasillas q a (i,j)
  let A := escalaWard (valorSitio p f)
  let A' := escalaWard (valorSitio q a)
  let D := 2*B^2*(2+B)+B^3+2*B^2*(1+B)
  obtain ⟨hs,hc⟩ := cambio_contraccion_ward e a (fun j => pesoTorre (valorSitio p j)) (errorWard p)
    (greenCasillas p f) (fun j => pesoTorre (valorSitio q j)) (errorWard q) (greenCasillas q a)
    hB (h.green a) h.peso h.eps h.pesoHijo h.epsHijo h.variaPeso h.variaEps (h.variaGreen a)
  have hN : 1≤N := by dsimp only [N]; exact_mod_cast Nat.le_add_left 1 k
  have he : |S-errorWard p f|≤B^2*(2+B)+B := by
    apply (abs_sub _ _).trans
    have h₁ := div_le_self (show 0≤B^2*(2+B) by positivity) hN
    have h₂ := div_le_self hB hN
    exact add_le_add (hs.trans h₁) ((h.eps f).trans h₂)
  have hx : |(Q-errorWard q a)-(S-errorWard p f)|≤(D+B)/N^2 := by
    rw [show (Q-errorWard q a)-(S-errorWard p f)=(Q-S)-(errorWard q a-errorWard p f) by ring]
    exact (abs_sub _ _).trans ((add_le_add hc (h.variaEps a)).trans_eq (by change D/N^2+B/N^2=_; ring))
  change |A'*(Q-errorWard q a)-A*(S-errorWard p f)|≤_
  rw [show A'*(Q-errorWard q a)-A*(S-errorWard p f)=A'*((Q-errorWard q a)-(S-errorWard p f))+
    (A'-A)*(S-errorWard p f) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  apply (add_le_add (mul_le_mul (h.escala a) hx (abs_nonneg _) (by norm_num : (0:ℝ)≤1))
    (mul_le_mul (h.variaEscala a) he (abs_nonneg _) (by positivity))).trans_eq
  change 1*((D+B)/N^2)+(B/N^2)*(B^2*(2+B)+B)=constanteCambioWard B/N^2
  dsimp only [constanteCambioWard,D]; ring

theorem cambio_casillas_desde_lineas {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1)) {t : ℝ}
    (h : ∀ i j, |greenTorre q i j-greenTorre p ((e.1.succAboveEmb.sumMap e.2.succAboveEmb) i)
      ((e.1.succAboveEmb.sumMap e.2.succAboveEmb) j)|≤t) (a b : Fin k×Fin k) :
    |greenCasillas q a b-greenCasillas p (retenida e a) (retenida e b)|≤4*t := by
  have h₁ := abs_le.mp (h (.inl a.1) (.inl b.1))
  have h₂ := abs_le.mp (h (.inl a.1) (.inr b.2))
  have h₃ := abs_le.mp (h (.inr a.2) (.inl b.1))
  have h₄ := abs_le.mp (h (.inr a.2) (.inr b.2))
  let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
  change |(greenTorre q (.inl a.1) (.inl b.1)+greenTorre q (.inl a.1) (.inr b.2)+
    greenTorre q (.inr a.2) (.inl b.1)+greenTorre q (.inr a.2) (.inr b.2))-
    (greenTorre p (f (.inl a.1)) (f (.inl b.1))+greenTorre p (f (.inl a.1)) (f (.inr b.2))+
    greenTorre p (f (.inr a.2)) (f (.inl b.1))+greenTorre p (f (.inr a.2)) (f (.inr b.2)))|≤4*t
  dsimp only [f]
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

end Erdos725.Articulo1
