import Erdos725Articulo1.TaylorDelta
import Erdos725Articulo1.DeterminanteHessiano
import Erdos725Articulo1.ProyeccionTorre

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Cancelación cúbica por casilla y errores de los términos de línea de A.9. -/
theorem cancelacion_casilla_delta {x s p e : ℝ} (hx : 0≤x) (hx1 : x≤e) (hs : |s|≤e) (he : e≤1/32)
    (hp : 0≤p) (hsmall : p<1/2) (hstat : p*(1-p)=x*Real.exp s) :
    let v := p-x-x*s
    let d := pesoTorre p-x
    |(-2*v+omegaTorre p+d-x*s)-(4/3*x^3-x*s^2/2)|≤75000*e^4 ∧
    |v-x^2|≤2070*e^3 ∧ |d-(x*s+2*x^2)|≤65011*e^3 ∧ |d|≤65014*e^2 := by
  dsimp only
  have he0 := hx.trans hx1
  have he1 : e≤1 := by linarith
  obtain ⟨h1,h2,h3⟩ := taylor_casilla_torre hx hx1 hs he hp hsmall hstat
  have hs2 : s^2≤e^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hxs : x*s^2≤e^3 := (mul_le_mul hx1 hs2 (sq_nonneg _) he0).trans_eq (by ring)
  have hxx : x^3≤e^3 := pow_le_pow_left₀ hx hx1 3
  have hh : |x^2*s|≤e^3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul (pow_le_pow_left₀ hx hx1 2) hs (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hxse : |x*s|≤e^2 := by
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul hx1 hs (abs_nonneg _) he0).trans_eq (by ring)
  have h43 : e^4≤e^3 := by simpa only [← pow_succ,mul_one] using mul_le_mul_of_nonneg_left he1 (pow_nonneg he0 3)
  have h32 : e^3≤e^2 := by simpa only [← pow_succ,mul_one] using mul_le_mul_of_nonneg_left he1 (pow_nonneg he0 2)
  refine ⟨?_,?_,?_,?_⟩
  · apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
      (abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,pow_nonneg he0 4]
  · apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,h43,hxs,hxx,
      (abs_le.mp hh).1,(abs_le.mp hh).2,mul_nonneg hx (sq_nonneg s),pow_nonneg hx 3,pow_nonneg he0 3]
  · apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp h2).1,(abs_le.mp h2).2,h43,hxs,hxx,
      (abs_le.mp hh).1,(abs_le.mp hh).2,mul_nonneg hx (sq_nonneg s),pow_nonneg hx 3,pow_nonneg he0 3]
  · apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp h2).1,(abs_le.mp h2).2,h43,h32,hxs,hxx,
      (abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hxse).1,(abs_le.mp hxse).2,mul_nonneg hx (sq_nonneg s),
      pow_nonneg hx 3,pow_le_pow_left₀ hx hx1 2,sq_nonneg x,sq_nonneg e]

noncomputable def masaPorLinea {n : ℕ} (d : Fin n → Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => ∑ j, d i j) (fun j => ∑ i, d i j)

theorem masa_por_linea_cota {n : ℕ} (d : Fin n → Fin n → ℝ) {v : ℝ} (hd : ∀ i j, |d i j|≤v)
    (i : Fin n ⊕ Fin n) : |masaPorLinea d i|≤n*v := by
  cases i with
  | inl i => exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (s:=univ) (fun j _ => hd i j))
  | inr i => exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (s:=univ) (fun j _ => hd j i))

theorem suma_celdas_cota {n : ℕ} (d : Fin n → Fin n → ℝ) {v : ℝ} (hd : ∀ i j, |d i j|≤v) :
    |sumaCeldas d|≤(n:ℝ)^2*v := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, n*v := sum_le_sum fun i _ => masa_por_linea_cota d hd (.inl i)
    _ = _ := by simp; ring

theorem simetria_inversa_hessiano {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    ((hessianoAjustado D)⁻¹)ᵀ=(hessianoAjustado D)⁻¹ := by
  have hb : (masaBloque D)ᵀ=masaBloque D := by ext i j; cases i <;> cases j <;> rfl
  have hm : (mediaSignada n)ᵀ=mediaSignada n := by ext i j; simp [mediaSignada,mul_comm]
  simp only [transpose_nonsing_inv,hessianoAjustado,transpose_add,diagonal_transpose,hb,hm]

theorem incidencia_menos_dos {n : ℕ} (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    {a : ℝ} (h : ∀ i j, |(G-1) i j|≤a) (i j : Fin n) : |valorIncidencia G i j-2|≤4*a := by
  have h1 := h (.inl i) (.inl i)
  have h2 := h (.inr j) (.inr j)
  have h3 := h (.inl i) (.inr j)
  have h4 := h (.inr j) (.inl i)
  simp only [Matrix.sub_apply,one_apply,ite_true,reduceCtorEq,if_false,sub_zero] at h1 h2 h3 h4
  dsimp [valorIncidencia]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
    (abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2]

end Erdos725.Articulo1

