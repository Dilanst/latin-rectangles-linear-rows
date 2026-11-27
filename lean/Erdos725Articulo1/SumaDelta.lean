import Erdos725Articulo1.PotencialDelta
import Erdos725Articulo1.DeltaIncidencia

open Finset Matrix

namespace Erdos725.Articulo1

private theorem diagonal_cambio {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) (a : Fin n ⊕ Fin n) :
    cambioHessiano d a a=masaPorLinea d a := by
  cases a <;> simp [cambioHessiano,masaBloque,Fintype.sum_sum_type,masaPorLinea]

/-- Sustitución de las entradas diagonales del cambio hessiano por las masas cuadradas.
Los parámetros V, Q y U dan cotas a escalas n⁻², n⁻² y n⁻³ por casilla. -/
theorem cuadrados_masas_delta {n : ℕ} (hn : 0<n) (D p : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hp : p∈doublyStochastic ℝ (Fin n))
    (s d : Matrix (Fin n) (Fin n) ℝ) {V Q U J : ℝ} (hU : 0≤U) (hJ : 0≤J)
    (hd : ∀ i j, |d i j|≤V/(n:ℝ)^2) (hq : ∀ i j, |D i j^2|≤Q/(n:ℝ)^2)
    (hu : ∀ i j, |p i j-D i j-D i j*s i j-D i j^2|≤U/(n:ℝ)^3)
    (hj : ∀ i j, |d i j-(D i j*s i j+2*D i j^2)|≤J/(n:ℝ)^3) :
    |(∑ a, (cambioHessiano d a a)^2)-∑ a,(masaCuadradaLinea D a)^2|≤
      2*(U+J)*(V+Q)/(n:ℝ)^2 := by
  let q := masaCuadradaLinea D
  let v := fun i j => p i j-D i j-D i j*s i j
  let w := fun i j => D i j*s i j
  let sqD := fun i j => D i j^2
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have he (a : Fin n ⊕ Fin n) : |masaPorLinea d a-q a|≤(U+J)/(n:ℝ)^2 := by
    have hv := masa_por_linea_cota (fun i j => v i j-sqD i j) hu a
    have hdw := masa_por_linea_cota (fun i j => d i j-(w i j+2*sqD i j)) hj a
    rw [masa_linea_resta] at hv hdw
    rw [masa_linea_suma] at hdw
    have h2 : masaPorLinea (fun i j => 2*sqD i j) a=2*q a := by
      cases a <;> simp [masaPorLinea,q,masaCuadradaLinea,sqD,← mul_sum]
    rw [h2] at hdw
    change |masaPorLinea v a-q a|≤_ at hv
    have hm : masaPorLinea v a+masaPorLinea w a=0 := masa_linea_margen hD hp s a
    have hx : (n:ℝ)*(U/(n:ℝ)^3)+n*(J/(n:ℝ)^3)=(U+J)/(n:ℝ)^2 := by field_simp
    rw [← hx]
    apply abs_le.mpr
    constructor <;> linarith only [hm,(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hdw).1,(abs_le.mp hdw).2]
  have hc (a : Fin n ⊕ Fin n) : |(masaPorLinea d a)^2-(q a)^2| ≤(U+J)*(V+Q)/(n:ℝ)^3 := by
    have h1 := masa_por_linea_cota d hd a
    have h2 : |q a|≤n*(Q/(n:ℝ)^2) := masa_por_linea_cota sqD hq a
    have hadd : |masaPorLinea d a+q a|≤(V+Q)/n := by
      apply (abs_add_le _ _).trans
      exact (add_le_add h1 h2).trans_eq (by field_simp)
    rw [sq_sub_sq,abs_mul,mul_comm |masaPorLinea d a+q a|]
    calc
      _ ≤ ((U+J)/(n:ℝ)^2)*((V+Q)/n) := mul_le_mul (he a) hadd (abs_nonneg _) (by positivity)
      _ = _ := by ring
  simp_rw [diagonal_cambio]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : Fin n ⊕ Fin n, (U+J)*(V+Q)/(n:ℝ)^3 := sum_le_sum fun a _ => hc a
    _ = _ := by simp [Fintype.card_sum]; field_simp; ring

noncomputable def terminoIncidencia (x σ h : ℝ) := 4/3*x^3-x*σ^2/2+(x*σ+2*x^2)*h/2

/-- Errores al reemplazar el potencial y el peso en el término de incidencia. -/
theorem resto_final_casilla_delta {x s σ d h v ω X S Z R I T J : ℝ}
    (hx : |x|≤X) (hs : |s|≤S) (hz : |σ|≤Z) (hr : |s-σ|≤R) (hi : |h|≤I)
    (ht : |(-2*v+ω+d-x*s)-(4/3*x^3-x*s^2/2)|≤T) (hj : |d-(x*s+2*x^2)|≤J) :
    |(-2*v+ω+d-x*s+d*h/2)-terminoIncidencia x σ h|≤T+J*I/2+X*R*(S+Z+I)/2 := by
  have hX := (abs_nonneg x).trans hx
  have hR := (abs_nonneg _).trans hr
  have hJ := (abs_nonneg _).trans hj
  have ha : |h-(s+σ)|≤S+Z+I := (abs_sub _ _).trans (by linarith only [hi,hs,hz,abs_add_le s σ])
  have he : (-2*v+ω+d-x*s+d*h/2)-terminoIncidencia x σ h =
      ((-2*v+ω+d-x*s)-(4/3*x^3-x*s^2/2))+
      (d-(x*s+2*x^2))*h/2+x*(s-σ)*(h-(s+σ))/2 := by dsimp [terminoIncidencia]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add ht
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact div_le_div_of_nonneg_right (mul_le_mul hj hi (abs_nonneg _) hJ) (by norm_num)
  · rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hx hr (abs_nonneg _) hX) ha
      (abs_nonneg _) (mul_nonneg hX hR)) (by norm_num)

end Erdos725.Articulo1

