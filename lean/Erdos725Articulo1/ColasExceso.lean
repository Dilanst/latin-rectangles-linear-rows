import Erdos725Articulo1.EtiquetasDiagramas

open Finset
namespace Erdos725.Articulo1.Diagramas

/-- Un factor geométrico controla el cociente hasta el corte de A.2. -/
theorem paso_exceso {a : ℝ} (ha : 0≤a) {j : ℕ} (hj : 0<j)
    (hc : Real.exp 1*((j:ℝ)+1)*a ≤ 1/2) :
    (((j:ℝ)+1)*a)^(j+1) ≤ (1/2)*((j:ℝ)*a)^j := by
  have hpos : 0<(j:ℝ) := by exact_mod_cast hj
  have he : (1+1/(j:ℝ))^j ≤ Real.exp 1 := by
    calc
      _ ≤ (Real.exp (1/(j:ℝ)))^j := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (1/(j:ℝ))]) _
      _ = _ := by rw [← Real.exp_nat_mul]; field_simp
  have hbase : ((j:ℝ)+1)*a = ((j:ℝ)*a)*(1+1/(j:ℝ)) := by field_simp
  rw [pow_succ]
  conv_lhs => lhs; rw [hbase,mul_pow]
  calc
    _ ≤ (((j:ℝ)*a)^j*Real.exp 1)*(((j:ℝ)+1)*a) := by gcongr
    _ = ((j:ℝ)*a)^j*(Real.exp 1*((j:ℝ)+1)*a) := by ring
    _ ≤ _ := by rw [mul_comm (1/2:ℝ)]; gcongr

/-- La suma de todos los excesos desde tres cuesta a lo sumo el doble del primer término. -/
theorem suma_excesos_altos {a : ℝ} (ha : 0≤a) (N : ℕ)
    (hc : Real.exp 1*((N:ℝ)+3)*a ≤ 1/2) :
    (∑ i ∈ range N, (1/2:ℝ)*(((i:ℝ)+3)*a)^(i+3)) ≤ (3*a)^3 := by
  let t (i : ℕ) : ℝ := (((i:ℝ)+3)*a)^(i+3)
  have hstep (i : ℕ) (hi : i<N) : t (i+1) ≤ (1/2)*t i := by
    have hN : (i:ℝ)+3+1 ≤ (N:ℝ)+3 := by exact_mod_cast (show i+3+1 ≤ N+3 by omega)
    have h := paso_exceso ha (j:=i+3) (by omega) (by
      push_cast
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le) ha).trans hc)
    simpa only [t,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_right_comm (i:ℝ) 1 3] using h
  have ht (r : ℕ) (hr : r≤N) : (∑ i ∈ range r, t i/2) + t r ≤ t 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      linarith [ih (by omega),hstep r (by omega)]
  have hb := ht N (by omega)
  have h0 : 0≤t N := pow_nonneg (by positivity) _
  have hh : t 0 = (3*a)^3 := by simp [t]
  rw [hh] at hb
  simp only [one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv]
  exact (by linarith : (∑ i ∈ range N, t i/2)≤(3*a)^3)

end Erdos725.Articulo1.Diagramas
