import Erdos725Articulo1.WickDerivacion

open Finset MvPolynomial

namespace Erdos725.Articulo1.Diagramas

noncomputable def momentoSigno (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1)*s*momentoSigno s n

private theorem paso_momento (s : ℝ) (n : ℕ) :
    momentoSigno s (n+1) = n*s*momentoSigno s (n-1) := by
  cases n with
  | zero => simp [momentoSigno]
  | succ n => simp [momentoSigno]

noncomputable def wickDiagonal {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun g : ι →₀ ℕ => ∏ i, momentoSigno (s i) (g i))

private theorem wick_mono {ι : Type*} [Fintype ι] (s : ι → ℝ) (g : ι →₀ ℕ) (a : ℝ) :
    wickDiagonal s (monomial g a) = a*∏ i, momentoSigno (s i) (g i) := by
  exact Finsupp.linearCombination_single _ _ _

theorem wickDiagonal_uno {ι : Type*} [Fintype ι] (s : ι → ℝ) : wickDiagonal s 1=1 := by
  change wickDiagonal s (monomial 0 1)=1
  rw [wick_mono]
  simp [momentoSigno]

theorem wickDiagonal_stein {ι : Type*} [Fintype ι] (s : ι → ℝ) (i : ι) (p : MvPolynomial ι ℝ) :
    wickDiagonal s (X i*p) = s i*wickDiagonal s (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add,map_add,hp,hq]
  | monomial g a =>
    rw [pderiv_monomial, X, monomial_mul,one_mul,wick_mono,wick_mono]
    let m (g : ι →₀ ℕ) (j : ι) := momentoSigno (s j) (g j)
    have hprod (f : ι →₀ ℕ) : (∏ j, m f j) = m f i * ∏ j ∈ univ.erase i, m f j :=
      (mul_prod_erase _ _ (mem_univ _)).symm
    change a*(∏ j, m (.single i 1+g) j) = _*(a*g i*(∏ j, m (g-.single i 1) j))
    rw [hprod,hprod]
    have hrest : (∏ j ∈ univ.erase i, m (.single i 1+g) j) = ∏ j ∈ univ.erase i, m (g-.single i 1) j := by
      apply prod_congr rfl
      intro j hj
      have he := ne_of_mem_erase hj
      simp [m,Finsupp.single_eq_of_ne he]
    rw [hrest]
    simp only [m,Finsupp.coe_add,Pi.add_apply,Finsupp.single_eq_same,Finsupp.coe_tsub,Pi.sub_apply]
    rw [add_comm 1, paso_momento]
    ring

end Erdos725.Articulo1.Diagramas
