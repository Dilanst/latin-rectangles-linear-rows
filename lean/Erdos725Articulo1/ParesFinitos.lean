import Erdos725Articulo1.Concentracion

open Finset

namespace Erdos725.Articulo1

namespace ParesFinitos

variable {D A : Type*} [Fintype D] [Fintype A] [DecidableEq A]
variable (u : D → A) (g : Equiv.Perm D)

noncomputable def peso (x y : A) : ℝ :=
  (∑ z : D, if u z = x ∧ u (g z) = y then (1 : ℝ) else 0) / Fintype.card D

theorem integrar_fila (x : A) (f : A → ℝ) :
    ∑ y, peso u g x y * f y = (∑ z : D, if u z = x then f (u (g z)) else 0) / Fintype.card D := by
  simp only [peso, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : u z = x
  · simp [h, ite_mul, eq_comm (a := u (g z))]
  · simp [h]

theorem marginal (x : A) :
    ∑ y, peso u g x y = ((univ.filter (fun z => u z = x)).card : ℝ) / Fintype.card D := by
  rw [card_filter]
  push_cast
  simpa only [mul_one] using integrar_fila u g x (fun _ => 1)

theorem masa [Nonempty D] : ∑ x, ∑ y, peso u g x y = 1 := by
  have h (x : A) := integrar_fila u g x (fun _ => 1)
  simp only [mul_one] at h
  simp_rw [h]
  rw [← sum_div, sum_comm]
  simp [eq_comm, Fintype.card_ne_zero]

omit [Fintype A] in
theorem noNeg (x y : A) : 0 ≤ peso u g x y := by
  unfold peso
  positivity

omit [Fintype A] in
theorem simetrico (hinv : Function.Involutive g) (x y : A) : peso u g x y = peso u g y x := by
  unfold peso
  congr 1
  have h := Equiv.sum_comp g (fun z => if u z = y ∧ u (g z) = x then (1 : ℝ) else 0)
  simpa only [show ∀ z, g (g z) = z from hinv, and_comm (a := u _ = y)] using h

omit [Fintype A] in
theorem sucesores {x y : A} (hp : 0 < peso u g x y) : ∃ z, u z = x ∧ u (g z) = y := by
  by_contra! h
  have h' : ∀ z, ¬(u z = x ∧ u (g z) = y) := by simpa using h
  simp [peso, h'] at hp

end ParesFinitos
end Erdos725.Articulo1
