import Erdos725Articulo1.Codegrados

open Finset

namespace Erdos725.Articulo1

/-- El cambio de nombres de las columnas conserva cada fibra uniforme [li.tex:2-4]. -/
def permutarColumnas {m n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm ↥(Lat m n) where
  toFun R := ⟨fun r => e.trans (R.val r), mem_filter.mpr ⟨mem_univ _, by
    intro r t h i
    exact (mem_filter.mp R.property).2 r t h (e i)⟩⟩
  invFun R := ⟨fun r => e.symm.trans (R.val r), mem_filter.mpr ⟨mem_univ _, by
    intro r t h i
    exact (mem_filter.mp R.property).2 r t h (e.symm i)⟩⟩
  left_inv R := by ext r i; simp
  right_inv R := by ext r i; simp

private theorem permutar_codigo {m n : ℕ} (e : Equiv.Perm (Fin n)) (R : ↥(Lat m n)) (i j : Fin n) :
    Codigo ((permutarColumnas e) R).val i j = Codigo R.val (e i) (e j) := rfl

theorem suma_codigo_columnas_iguales {m n : ℕ} (i j h : Fin n) (hij : i ≠ j) (hih : i ≠ h) :
    ∑ R : ↥(Lat m n), Codigo R.val i h = ∑ R : ↥(Lat m n), Codigo R.val i j := by
  have hs := Equiv.sum_comp (permutarColumnas (Equiv.swap j h) (m := m)) (fun R => Codigo R.val i j)
  simpa [permutar_codigo, Equiv.swap_apply_of_ne_of_ne hij hih] using hs

/-- Media exacta del codegrado para dos columnas fijas [li.tex:24-28]. -/
theorem media_codigo {m n : ℕ} (i j : Fin n) (hij : i ≠ j) (hm : m ≤ n) :
    (∑ R : ↥(Lat m n), (Codigo R.val i j : ℝ)) / L m n =
      (m : ℝ) * ((m : ℝ)-1) / ((n : ℝ)-1) := by
  have hsize : 1 < n := by
    by_contra! h
    exact hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))
  have hh : ∀ h ∈ (univ : Finset (Fin n)).erase i,
      ∑ R : ↥(Lat m n), Codigo R.val i h = ∑ R : ↥(Lat m n), Codigo R.val i j := by
    intro h hb
    exact suma_codigo_columnas_iguales i j h hij (ne_of_mem_erase hb).symm
  have double : (n-1) * (∑ R : ↥(Lat m n), Codigo R.val i j) = L m n * (m * (m-1)) := calc
    _ = ∑ h ∈ univ.erase i, ∑ R : ↥(Lat m n), Codigo R.val i h := by
      rw [sum_congr rfl hh]
      simp [card_erase_of_mem]
    _ = _ := by
      rw [sum_comm]
      have hb (R : ↥(Lat m n)) := suma_codigo_otros (mem_filter.mp R.property).2 i
      simp [hb, L]
  have hL : (0 : ℝ) < L m n := by exact_mod_cast L_pos m n hm
  have hn : (1 : ℝ) < n := by exact_mod_cast hsize
  have he : (((n-1 : ℕ) : ℝ)) * (∑ R : ↥(Lat m n), (Codigo R.val i j : ℝ)) =
      (L m n : ℝ) * ((m : ℝ) * ((m-1 : ℕ) : ℝ)) := by exact_mod_cast double
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at he
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div] at he ⊢
    exact (div_eq_zero_iff.mpr (Or.inl ((mul_eq_zero.mp he).resolve_left (by linarith))))
  | succ t =>
    rw [div_eq_div_iff (ne_of_gt hL) (by linarith)]
    push_cast at he ⊢
    linarith

end Erdos725.Articulo1
