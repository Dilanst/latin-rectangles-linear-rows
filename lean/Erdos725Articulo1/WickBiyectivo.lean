import Erdos725Articulo1.WickPolar

open Finset MeasureTheory ComplexConjugate

namespace Erdos725.Articulo1

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {K : ℕ}

private theorem cuenta_colores (f : α→Fin K) (g : β→Fin K) :
    (Fintype.card {e : α≃β // ∀ i, g (e i)=f i} : ℂ) =
      ∑ e : α≃β, if ∀ i, g (e i)=f i then (1:ℂ) else 0 := by
  classical
  simp [Fintype.card_subtype]

private theorem permuta_colores (U : (α→Fin K)→ℂ) (V : (β→Fin K)→ℂ) :
    (∑ f : α→Fin K, ∑ g : β→Fin K, (U f*V g)*(Fintype.card {e : α≃β // ∀i, g (e i)=f i} : ℂ)) =
      ∑ e : α≃β, ∑ f : α→Fin K, U f*V (f ∘ e.symm) := by
  classical
  simp_rw [cuenta_colores,mul_sum]
  conv_lhs => enter [2,f]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  have he (g : β→Fin K) : (∀i, g (e i)=f i) ↔ g=f ∘ e.symm := by
    constructor
    · intro h
      funext j
      simpa using h (e.symm j)
    · rintro rfl
      simp
  simp_rw [he,mul_ite,mul_one,mul_zero]
  simp

/-- Regla de Wick para dos familias de formas lineales de las coordenadas polares. -/
theorem wick_polar_biyectivo (P : α→Fin K→ℂ) (Q : β→Fin K→ℂ) :
    (∫ w, (∏ i, formaPolar P w i)*(∏ j, conj (formaPolar Q w j)) ∂leyPolar K) =
      ∑ e : α≃β, ∏ i, ∑ l, P i l*conj (Q (e i) l) := by
  rw [media_formas_emparejadas,permuta_colores (fun f => ∏ i, P i (f i)) (fun g => ∏ j, conj (Q j (g j)))]
  apply sum_congr rfl
  intro e _
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib,← e.prod_comp (fun j => conj (Q j ((f ∘ e.symm) j)))]
  simp

end Erdos725.Articulo1
