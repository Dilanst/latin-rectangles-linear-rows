import Erdos725Articulo1.ProductoWick

open Finset Matrix PowerSeries

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι]

/-- El centrado por columnas elimina la potencia lineal de todas las contracciones. -/
theorem anula_lineal (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P))
    (hc : ∀ j, ∑ i, A i j = 0) (P : Pol ι) : L (sumaVariables * P) = 0 := by
  have hd (Q : Pol ι) : (∑ a, derivaFila A a Q) = 0 := by
    induction Q using MvPolynomial.induction_on with
    | C r => simp [derivaFila,MvPolynomial.C_eq_smul_one]
    | add u v hu hv => simp [map_add,sum_add_distrib,hu,hv]
    | mul_X u j hu =>
      simp only [Derivation.leibniz,smul_eq_mul,sum_add_distrib,← mul_sum,hu,mul_zero,add_zero]
      simp [derivaFila,← map_sum,hc]
  rw [sumaVariables,sum_mul,map_sum]
  simp_rw [h]
  rw [← map_sum,hd,map_zero]

theorem borra_exp_lineal (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P))
    (hc : ∀ j, ∑ i, A i j = 0) (f : PowerSeries (Pol ι)) (k : ℕ) :
    L (coeff k (f * expFormal (-sumaVariables))) = L (coeff k f) := by
  classical
  rw [mul_comm,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,sum_eq_single 0]
  · simp [expFormal,coeff_rescale]
  · intro q _ hq
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    simp only [expFormal,coeff_rescale,coeff_exp,pow_succ]
    let y := sumaVariables (ι:=ι)
    change L (((-y)^d * -y * _) * _) = 0
    rw [show ∀ v w : Pol ι, ((-y)^d * -y * v) * w = y * (-((-y)^d * v * w))
      from fun v w => by ring]
    exact anula_lineal A L h hc _
  · simp

end Erdos725.Articulo1.Diagramas
