import Erdos725Articulo1.ConstantesInsercion

open Finset Matrix

namespace Erdos725.Articulo1

/-- Los trece mayorantes de la tabla de parte_04.tex, en su orden de aparición. -/
noncomputable def tablaH7 (C M g γ k : ℝ) : Fin 13→ℝ :=
  let a := C/k
  let t := (7/6)*a
  let κ := g/k
  let s := 6*M*a
  let ρ := (8/3)*a+(28/3)*κ
  let z := (3/2)*M*((4/3)*a^2+4*t*κ)+61*M^3*a^2
  let e := 4*κ+5*a
  let X := e*((7/3)*M+1)
  let o := (4/3)*a^2+(58/10)*a*s+(12/10)*t^2
  ![(23/3)*a^2+(8/3)*a*κ,
    (8/3)*a*κ,
    κ*ρ,
    z*ρ,
    (7/3)*k*z^2,
    (35/100)*k*s^3,
    (72/10)*a^2,
    (59/10)*a^2*k*s+(37/10)*a*k*s^2+(7/3)*C*z,
    (28/3)*k*z*κ+(42/10)*k*s^2*κ+(28/3)*C*z+(187/10)*a*k*s^2+((263/10)*a^2+(94/10)*a*κ)*k*s,
    (2*k*o^2+(152/10)*t*k*s^2+2*((28/10)*t)^2)/(2*γ^2),
    ((7/12)*X)^2,
    (2/3)*a*X,
    (21/10)*t*e+(28/3)*e*κ+(12*a^2+12*a*κ)*((7/3)*M+10/3)]

/-- Coeficientes de k⁻² y k⁻³ de cada celda de la tabla. -/
noncomputable def polinomiosH7 (C M g γ : ℝ) : Fin 13→ℝ×ℝ :=
  let t := (7/6)*C
  let s := 6*M*C
  let ρ := (8/3)*C+(28/3)*g
  let z := (3/2)*M*((4/3)*C^2+4*t*g)+61*M^3*C^2
  let e := 4*g+5*C
  let X := e*((7/3)*M+1)
  let o := (4/3)*C^2+(58/10)*C*s+(12/10)*t^2
  ![((23/3)*C^2+(8/3)*C*g,0),
    ((8/3)*C*g,0),
    (g*ρ,0),
    (0,z*ρ),
    (0,(7/3)*z^2),
    ((35/100)*s^3,0),
    (72/10*C^2,0),
    ((59/10)*C^2*s+(37/10)*C*s^2+(7/3)*C*z,0),
    ((28/3)*z*g+(42/10)*s^2*g+(28/3)*C*z+(187/10)*C*s^2+((263/10)*C^2+(94/10)*C*g)*s,0),
    (((152/10)*t*s^2+2*((28/10)*t)^2)/(2*γ^2),(2*o^2)/(2*γ^2)),
    (((7/12)*X)^2,0),
    ((2/3)*C*X,0),
    ((21/10)*t*e+(28/3)*e*g+(12*C^2+12*C*g)*((7/3)*M+10/3),0)]

set_option maxHeartbeats 2000000 in
theorem escala_tabla_H7 (C M g γ k : ℝ) (hk : 0<k) (hg : 0<γ) (i : Fin 13) :
    k^2*tablaH7 C M g γ k i=(polinomiosH7 C M g γ i).1+(polinomiosH7 C M g γ i).2/k := by
  fin_cases i <;> norm_num [tablaH7,polinomiosH7,Matrix.cons_val_succ]
  all_goals field_simp
  all_goals ring

theorem grado_tres_no_negativo_H7 {C M g γ : ℝ} (hC : 0≤C) (hM : 0≤M) (hg : 0≤g)
    (i : Fin 13) : 0≤(polinomiosH7 C M g γ i).2 := by
  fin_cases i <;> norm_num [polinomiosH7,Matrix.cons_val_succ] <;> positivity

noncomputable def signoErroresH7 : Fin 13→ℝ :=
  ![1,-1,-1,-1,-1,-1,1,1,1/2,1,1,-1,-1/2]

noncomputable def CrInsercion (C M g γ k1 : ℝ) := k1^2*∑ i, tablaH7 C M g γ k1 i

theorem cota_suma_firmada_H7 {C M g γ k1 k : ℝ} (hC : 0≤C) (hM : 0≤M) (hg : 0≤g)
    (hγ : 0<γ) (hk1 : 0<k1) (hk : k1≤k) (E : Fin 13→ℝ)
    (hE : ∀i, |E i|≤tablaH7 C M g γ k i) :
    |∑ i, signoErroresH7 i*E i|≤CrInsercion C M g γ k1/k^2 := by
  have hk0 := hk1.trans_le hk
  have hS (i : Fin 13) : |signoErroresH7 i|≤1 := by fin_cases i <;> norm_num [signoErroresH7,Matrix.cons_val_succ]
  apply (le_div_iff₀ (sq_pos_of_pos hk0)).mpr
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (sq_nonneg _)).trans
  simp only [CrInsercion,sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  have hbound := (mul_le_mul_of_nonneg_right (hS i) (abs_nonneg (E i))).trans ((one_mul _).le.trans (hE i))
  rw [mul_comm _ (k^2)]
  apply (mul_le_mul_of_nonneg_left hbound (sq_nonneg k)).trans
  rw [escala_tabla_H7 _ _ _ _ _ hk0 hγ,escala_tabla_H7 _ _ _ _ _ hk1 hγ]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (grado_tres_no_negativo_H7 hC hM hg i) hk1 hk)

end Erdos725.Articulo1
