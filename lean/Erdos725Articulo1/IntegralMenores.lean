import Erdos725Articulo1.WickBiyectivo
import Erdos725Articulo1.MenoresBiyectivos

open Finset MeasureTheory Matrix ComplexConjugate

namespace Erdos725.Articulo1

variable {K : ℕ}

noncomputable def menoresComplejos (b : Matrix (Fin K) (Fin K) ℝ) (z : ℂ) :=
  ∑ I : Finset (Fin K), z^I.card*(sumaMenores b I : ℂ)

theorem menoresComplejos_real (b : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) :
    menoresComplejos b (s:ℂ) = (polinomioMenores b s : ℂ) := by
  simp [menoresComplejos,polinomioMenores]

noncomputable def productoPolar (P Q : Fin K→Fin K→ℂ) (w : EspacioPolar K) :=
  (∏ j, (1+formaPolar P w j))*(∏ i, (1+conj (formaPolar Q w i)))

private theorem producto_todos_los_menores (P Q : Fin K→Fin K→ℂ) (w : EspacioPolar K) :
    productoPolar P Q w = ∑ I : Finset (Fin K), ∑ V : Finset (Fin K),
      (∏ j : I, formaPolar (fun y : I => P y) w j)*(∏ i : V, conj (formaPolar (fun y : V => Q y) w i)) := by
  classical
  unfold productoPolar
  simp only [add_comm (1:ℂ),Fintype.prod_add,prod_const_one,mul_one,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro V _
  rw [← prod_coe_sort I (formaPolar P w),← prod_coe_sort V (fun i => conj (formaPolar Q w i))]
  rfl

theorem integrable_productoPolar (P Q : Fin K→Fin K→ℂ) : Integrable (productoPolar P Q) (leyPolar K) := by
  have hr : productoPolar P Q = _ := funext (producto_todos_los_menores P Q)
  rw [hr]
  exact integrable_finset_sum _ (fun I _ => integrable_finset_sum _ (fun V _ =>
    integrable_formas_polares (fun j : I => P j) (fun i : V => Q i)))

/-- Identidad de Wick para el polinomio complejo de todos los menores. -/
theorem integral_polar_menores (b : Matrix (Fin K) (Fin K) ℝ) (z : ℂ) (P Q : Fin K→Fin K→ℂ)
    (hc : ∀ i j, ∑ l, P j l*conj (Q i l) = z*b i j) :
    (∫ w, productoPolar P Q w ∂leyPolar K) = menoresComplejos b z := by
  classical
  simp_rw [producto_todos_los_menores]
  rw [integral_finset_sum _ (fun (I : Finset (Fin K)) _ => integrable_finset_sum _ (fun (V : Finset (Fin K)) _ =>
    integrable_formas_polares (fun j : I => P j) (fun i : V => Q i)))]
  unfold menoresComplejos
  apply sum_congr rfl
  intro I _
  rw [integral_finset_sum _ (fun (V : Finset (Fin K)) _ => integrable_formas_polares (fun j : I => P j) (fun i : V => Q i)),
    sumaMenores_eq_permanentes]
  simp only [Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro V _
  rw [wick_polar_biyectivo]
  unfold permanenteMenor
  simp only [hc,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,Complex.ofReal_sum,Complex.ofReal_prod,mul_sum]

end Erdos725.Articulo1
