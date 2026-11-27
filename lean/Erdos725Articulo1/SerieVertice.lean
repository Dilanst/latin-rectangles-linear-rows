import Erdos725Articulo1.WickExcesoUno

open PowerSeries
open scoped PowerSeries

namespace Erdos725.Articulo1.Diagramas

private noncomputable def eNeg := PowerSeries.rescale (-1:ℚ) (PowerSeries.exp ℚ)
private noncomputable def ePar := PowerSeries.expand 2 (by decide) (PowerSeries.rescale (1/2:ℚ) (PowerSeries.exp ℚ))

private theorem deriv_neg : derivative ℚ eNeg = -eNeg := by
  ext n
  simp [coeff_derivative,eNeg,coeff_rescale,pow_succ,Nat.factorial_succ]
  field_simp

private theorem deriv_par : derivative ℚ ePar = X*ePar := by
  ext n
  rw [coeff_derivative]
  cases n with
  | zero => norm_num [ePar,coeff_expand]
  | succ n =>
    rw [coeff_succ_X_mul]
    rw [ePar,coeff_expand,coeff_expand]
    by_cases hn : 2∣n
    · obtain ⟨m,rfl⟩ := hn
      simp [coeff_rescale]
      field_simp
      ring_nf
      rw [show (2+m*2)/2=m+1 by omega,Nat.factorial_succ,pow_succ]
      push_cast
      ring
    · rw [if_neg hn,if_neg (by omega)]; simp

/-- Ecuación diferencial de la serie de los vértices. -/
theorem diferencial_vertice : (1+X)*derivative ℚ serieVertice = X^2*serieVertice := by
  change (1+X)*derivative ℚ ((1+X)*(eNeg*ePar)) = X^2*((1+X)*(eNeg*ePar))
  rw [Derivation.leibniz,Derivation.leibniz,map_add,Derivation.map_one_eq_zero,derivative_X,deriv_neg,deriv_par]
  simp only [smul_eq_mul,zero_add,mul_one]
  ring

/-- Forma de la recurrencia que comienza en el grado tres. -/
theorem recurrencia_phi (n : ℕ) : (n+3:ℚ)*phi (n+3) = phi n-(n+2:ℚ)*phi (n+2) := by
  have h := congrArg (coeff (n+2)) diferencial_vertice
  simp only [add_mul,one_mul,map_add,pow_two,mul_assoc,coeff_succ_X_mul,coeff_derivative] at h
  simp only [phi]
  push_cast at h
  linarith

/-- Todos los grados, sin truncar la serie de A.2. -/
theorem abs_phi_le_uno (g : ℕ) : |phi g| ≤ 1 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    cases g with
    | zero => rw [primeros_phi.1]; norm_num
    | succ g =>
      cases g with
      | zero => rw [primeros_phi.2.1]; norm_num
      | succ g =>
        cases g with
        | zero => rw [primeros_phi.2.2.1]; norm_num
        | succ n =>
          have hr := congrArg abs (recurrencia_phi n)
          rw [abs_mul,abs_of_nonneg (by positivity : (0:ℚ)≤n+3)] at hr
          have h1 := ih n (by omega)
          have h2 := ih (n+2) (by omega)
          have h3 := abs_sub (phi n) ((n+2:ℚ)*phi (n+2))
          rw [abs_mul,abs_of_nonneg (by positivity : (0:ℚ)≤n+2)] at h3
          change |phi (n+3)| ≤ 1
          by_contra! hh
          nlinarith [mul_nonneg (show (0:ℚ)≤n+2 by positivity) (sub_nonneg.mpr h2),
            mul_pos (show (0:ℚ)<n+3 by positivity) (sub_pos.mpr hh)]

end Erdos725.Articulo1.Diagramas
