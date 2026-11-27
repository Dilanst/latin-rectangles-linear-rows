import Erdos725Articulo1.ParesFinitos

open Finset

namespace Erdos725.Articulo1.ParesFinitos

variable {A : Type*} [Fintype A] [DecidableEq A] {D : A → Type*} [∀ x, Fintype (D x)]
variable (g : Equiv.Perm (Sigma D))

theorem fila_sigma (x : A) (f : A → ℝ) :
    ∑ y, peso Sigma.fst g x y * f y = (∑ z : D x, f (g ⟨x,z⟩).1) / Fintype.card (Sigma D) := by
  rw [integrar_fila, Fintype.sum_sigma]
  congr 1
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem marginal_sigma (x : A) :
    ∑ y, peso Sigma.fst g x y = (Fintype.card (D x) : ℝ) / Fintype.card (Sigma D) := by
  simpa only [mul_one, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] using
    fila_sigma g x (fun _ => 1)

end Erdos725.Articulo1.ParesFinitos
