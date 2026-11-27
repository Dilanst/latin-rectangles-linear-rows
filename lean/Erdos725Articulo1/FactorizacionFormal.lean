import Erdos725Articulo1.LaplaceWick
import Erdos725Articulo1.DerechaF2

open Finset Matrix PowerSeries

namespace Erdos725.Articulo1.Diagramas

private theorem producto_monomios {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Pol ι) :
    (∏ i ∈ s, C (f i) * X) = C (∏ i ∈ s, f i) * X^s.card := by
  simp [prod_mul_distrib,map_prod]

private theorem mitad {α ι : Type*} [Fintype α] (f : α → Pol ι) :
    (∏ i, (1 + C (f i) * X)) = ∑ s : Finset α, C (∏ i : s, f i) * X ^ s.card := by
  classical
  simp only [add_comm (1 : PowerSeries (Pol ι)),Fintype.prod_add,prod_const_one,mul_one]
  apply sum_congr rfl
  intro s _
  rw [prod_coe_sort s f]
  simp [prod_mul_distrib,map_prod]

theorem coef_izquierda_F2 {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ)
    (L : Pol (Fin K ⊕ Fin K) →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila (bloque b) a P)) (n : ℕ) :
    L (coeff (2*n) productoLineal) = coeff n (menoresFormal b) := by
  classical
  unfold productoLineal menoresFormal
  rw [Fintype.prod_sum_type,mitad,mitad,mul_comm]
  simp only [sum_mul,mul_sum,map_sum]
  apply sum_congr rfl
  intro I _
  rw [sumaMenores_eq_permanentes,map_sum,mul_sum,map_sum]
  apply sum_congr rfl
  intro V _
  rw [mul_mul_mul_comm,← map_mul,← pow_add, coeff_C_mul_X_pow,mul_comm (X^I.card),coeff_C_mul_X_pow]
  have hm := momento_bipartito b L h1 h (↥I) (↥V) Subtype.val Subtype.val
  have hh : L ((∏ j : V, MvPolynomial.X (Sum.inl (j : Fin K))) *
      (∏ i : I, MvPolynomial.X (Sum.inr (i : Fin K)))) = permanenteMenor b I V := by
    rw [mul_comm]
    exact hm
  by_cases hc : I.card=V.card
  · split_ifs <;> first | exact hh | exact L.map_zero | omega
  · haveI : IsEmpty (↥I ≃ ↥V) := ⟨fun e => hc (by simpa using Fintype.card_congr e)⟩
    have hz : permanenteMenor b I V = 0 := by simp [permanenteMenor]
    rw [hz] at hh ⊢
    split_ifs <;> first | exact hh | exact L.map_zero

/-- Factorización (F2) de la parte A.5 para la matriz bipartita centrada.
La igualdad en el anillo de series identifica todos sus coeficientes. -/
theorem F2_formal {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ)
    (hf : ∀ i, ∑ j, b i j = 0) (hc : ∀ j, ∑ i, b i j = 0) :
    menoresFormal b = prefactorFormal b * wickFormal b := by
  have hs : (bloque b)ᵀ=bloque b := by
    ext i j
    cases i <;> cases j <;> rfl
  obtain ⟨L,h1,h⟩ := existe_funcional_wick _ hs
  ext n
  exact (coef_izquierda_F2 b L h1 h n).symm.trans (coef_derecha_F2 b L h1 h hf hc n).symm

end Erdos725.Articulo1.Diagramas
