import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1.Diagramas

/-- Cota de la cuenta de emparejamientos del argumento de exceso [ap_clases.tex:59–66]. -/
theorem cota_doble_factorial (p : ℕ) : Nat.doubleFactorial (2*p-1) ≤ 2^p * p.factorial := by
  induction p with
  | zero => decide
  | succ p ih =>
    cases p with
    | zero => decide
    | succ p =>
      rw [show 2*(p+1+1)-1 = (2*(p+1)-1)+2 by omega, Nat.doubleFactorial_add_two,
        Nat.factorial_succ, pow_succ]
      calc
        _ ≤ (2*(p+1+1))*(2^(p+1)*(p+1).factorial) := by gcongr; omega
        _ = _ := by ring

/-- Los j factores nuevos del factorial son todos a lo sumo v+j. -/
theorem cota_cociente_factorial (v j : ℕ) : (v+j).factorial ≤ (v+j)^j * v.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc
      _ ≤ (v+j+1)*((v+j)^j*v.factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (v+j+1)*((v+j+1)^j*v.factorial) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = _ := by ring

/-- Cuenta de las sucesiones positivas de grados y los factores de emparejamiento.
Es la parte combinatoria, antes de sumar los índices de las líneas. -/
theorem cuenta_ponderada (j : ℕ) (hj : 1≤j) :
    2*(∑ i ∈ range (2*j), ((2*j-1).choose i : ℝ)*
      (Nat.doubleFactorial (2*(i+1+j)-1) / ((i+1).factorial:ℝ))) ≤ (96*(j:ℝ))^j := by
  have hc (i : ℕ) (hi : i∈range (2*j)) : Nat.doubleFactorial (2*(i+1+j)-1) ≤
      8^j*(3*j)^j*(i+1).factorial := by
    have hle : i+1+j≤3*j := by have := mem_range.mp hi; omega
    calc
      _ ≤ 2^(i+1+j)*(i+1+j).factorial := cota_doble_factorial _
      _ ≤ 2^(3*j)*((3*j)^j*(i+1).factorial) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hle)
          ((cota_cociente_factorial (i+1) j).trans (by gcongr))
      _ = _ := by rw [pow_mul]; norm_num; ring
  have hb (i : ℕ) (hi : i ∈ range (2*j)) :
      (Nat.doubleFactorial (2*(i+1+j)-1) / ((i+1).factorial:ℝ)) ≤
        ((8:ℝ)^j*(3*j)^j) := by
    apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (i+1))).mpr
    exact_mod_cast hc i hi
  have hsum : (∑ i ∈ range (2*j), ((2*j-1).choose i : ℝ)) = 2^(2*j-1) := by
    exact_mod_cast (show (∑ i ∈ range (2*j), (2*j-1).choose i) = 2^(2*j-1) by
      conv_lhs => rw [show 2*j = (2*j-1)+1 by omega]
      simp [Nat.sum_range_choose])
  calc
    _ ≤ 2*(∑ i ∈ range (2*j), ((2*j-1).choose i:ℝ)*((8:ℝ)^j*(3*j)^j)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (Nat.cast_nonneg _)
    _ = (2:ℝ)^(2*j)*((8:ℝ)^j*(3*j)^j) := by
      rw [← sum_mul,hsum,show (2:ℝ)^(2*j) = 2^(2*j-1)*2 by
        rw [← pow_succ]; congr 1; omega]; ring
    _ = _ := by rw [pow_mul,← mul_assoc,← mul_pow,← mul_pow]; congr 1; ring

end Erdos725.Articulo1.Diagramas
