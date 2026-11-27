import Mathlib

open Finset

namespace Erdos725.Articulo1

/-- Par intercambiable finito con función antisimétrica `F` y esperanza condicional `f`.
La identidad por fila expresa la esperanza condicional incluso con marginal nula. -/
structure DatosChatterjee (S : Type*) [Fintype S] where
  p : S → S → ℝ
  noNeg : ∀ x y, 0 ≤ p x y
  sim : ∀ x y, p x y = p y x
  masa : ∑ x, ∑ y, p x y = 1
  F : S → S → ℝ
  anti : ∀ x y, F x y = -F y x
  f : S → ℝ
  regresion : ∀ x, (∑ y, p x y) * f x = ∑ y, p x y * F x y

namespace DatosChatterjee

variable {S : Type*} [Fintype S] (d : DatosChatterjee S)

noncomputable def marginal (x : S) : ℝ := ∑ y, d.p x y

/-- Condición v(X) ≤ C, multiplicada por dos veces la probabilidad de cada estado. -/
def varianzaAcotada (C : ℝ) : Prop :=
  ∀ x, (∑ y, d.p x y * |(d.f x - d.f y) * d.F x y|) ≤ 2 * C * d.marginal x

noncomputable def mgf (s : ℝ) : ℝ := ∑ x, d.marginal x * Real.exp (s * d.f x)

theorem marginal_noNeg (x : S) : 0 ≤ d.marginal x := sum_nonneg fun y _ => d.noNeg x y

theorem simetrizacion (g : S → ℝ) :
    (∑ x, d.marginal x * d.f x * g x) =
      (∑ x, ∑ y, d.p x y * d.F x y * (g x - g y)) / 2 := by
  have hflip : (∑ x, ∑ y, d.p x y * d.F x y * g y) =
      -(∑ x, ∑ y, d.p x y * d.F x y * g x) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [d.sim y x, d.anti y x]
    ring
  simp only [marginal, d.regresion, sum_mul, mul_sub, sum_sub_distrib, hflip]
  ring

/-- Primera conclusión del lema 4.2. -/
theorem media_cero : ∑ x, d.marginal x * d.f x = 0 := by
  simpa using d.simetrizacion (fun _ => 1)

private theorem exp_resta_ordenada {a b : ℝ} (hab : b ≤ a) :
    2 * (Real.exp a - Real.exp b) ≤ (a - b) * (Real.exp a + Real.exp b) := by
  let G := fun x : ℝ => (x - 2) * Real.exp x + x + 2
  have hder (x : ℝ) : HasDerivAt G ((x - 1) * Real.exp x + 1) x := by
    dsimp [G]
    convert (((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2) using 1
    dsimp
    ring
  have hmono : Monotone G := monotone_of_deriv_nonneg
    (fun x => (hder x).differentiableAt) (fun x => by
      rw [(hder x).deriv]
      have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
      linarith)
  have h := hmono (show 0 ≤ a - b by linarith)
  simp [G] at h
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg b)
  have hprod : Real.exp (a - b) * Real.exp b = Real.exp a := by rw [← Real.exp_add, sub_add_cancel]
  nlinarith only [hmul, congrArg (fun u : ℝ => u * (a - b - 2)) hprod, hprod]

private theorem exp_resta_abs (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) / 2 := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [exp_resta_ordenada h]
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h), add_comm (Real.exp a)]
    linarith [exp_resta_ordenada h]

private theorem derivada_mgf (s : ℝ) :
    HasDerivAt d.mgf (∑ x, d.marginal x * d.f x * Real.exp (s * d.f x)) s := by
  unfold mgf
  apply HasDerivAt.fun_sum
  intro x _
  convert (((hasDerivAt_id s).mul_const (d.f x)).exp.const_mul (d.marginal x)) using 1
  dsimp
  ring

private theorem sim_cuadratica (x y : S) :
    d.p x y * |(d.f x - d.f y) * d.F x y| = d.p y x * |(d.f y - d.f x) * d.F y x| := by
  rw [d.sim x y, d.anti x y, show d.f x - d.f y = -(d.f y - d.f x) by ring, neg_mul_neg]

private theorem cota_derivada (C : ℝ) (hv : d.varianzaAcotada C) (s : ℝ) (hs : 0 ≤ s) :
    (∑ x, d.marginal x * d.f x * Real.exp (s * d.f x)) ≤ C * s * d.mgf s := by
  let g := fun x => Real.exp (s * d.f x)
  let w := fun x y => d.p x y * |(d.f x - d.f y) * d.F x y|
  have hxy (x y : S) : d.p x y * d.F x y * (g x - g y) ≤
      s / 2 * (w x y * g x + w x y * g y) := by
    have h := exp_resta_abs (s * d.f x) (s * d.f y)
    rw [← mul_sub, abs_mul, abs_of_nonneg hs] at h
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (d.F x y))
    rw [← abs_mul] at h'
    have h'' := (le_abs_self (d.F x y * (g x - g y))).trans h'
    have h''' := mul_le_mul_of_nonneg_left h'' (d.noNeg x y)
    dsimp [w, g] at *
    rw [abs_mul]
    linarith only [h''']
  have hswap : (∑ x, ∑ y, w x y * g y) = ∑ x, ∑ y, w x y * g x := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [show w y x = w x y from d.sim_cuadratica y x]
  have hlocal : (∑ x, ∑ y, w x y * g x) ≤ 2 * C * d.mgf s := by
    simp only [← sum_mul]
    calc
      _ ≤ ∑ x, (2 * C * d.marginal x) * g x := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (hv x) (Real.exp_nonneg _)
      _ = _ := by simp only [mgf, g, mul_assoc, mul_sum]
  have htotal := sum_le_sum (s := (univ : Finset S)) fun x _ =>
    sum_le_sum (s := (univ : Finset S)) fun y _ => hxy x y
  simp only [← mul_sum, sum_add_distrib, hswap] at htotal
  rw [d.simetrizacion g]
  nlinarith only [htotal, mul_le_mul_of_nonneg_left hlocal hs]

private theorem mgf_parametro_noNeg (C : ℝ) (hv : d.varianzaAcotada C) (s : ℝ) (hs : 0 ≤ s) :
    d.mgf s ≤ Real.exp (C * s ^ 2 / 2) := by
  let M := fun u => d.mgf u * Real.exp (-(C * u ^ 2 / 2))
  let D := fun u => (∑ x, d.marginal x * d.f x * Real.exp (u * d.f x)) *
    Real.exp (-(C * u ^ 2 / 2)) + d.mgf u * (Real.exp (-(C * u ^ 2 / 2)) * (-(C * u)))
  have hE (u : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-(C * x ^ 2 / 2)))
      (Real.exp (-(C * u ^ 2 / 2)) * (-(C * u))) u := by
    convert ((((hasDerivAt_pow 2 u).const_mul C).div_const 2).neg.exp) using 1
    dsimp
    ring
  have hD (u : ℝ) : HasDerivAt M (D u) u := (d.derivada_mgf u).mul (hE u)
  have hanti : AntitoneOn M (Set.Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x _ => (hD x).continuousAt.continuousWithinAt)
    (fun x _ => (hD x).hasDerivWithinAt) (fun x hx => by
      dsimp [D]
      have h := d.cota_derivada C hv x (interior_subset hx)
      nlinarith only [mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-(C * x ^ 2 / 2)))])
  have h := hanti (show (0 : ℝ) ≤ 0 from le_rfl) hs hs
  have hzero : d.mgf 0 = 1 := by simpa [mgf, marginal] using d.masa
  simp only [M, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero,
    hzero, Real.exp_neg, ← div_eq_mul_inv, div_one] at h
  exact (div_le_one (Real.exp_pos _)).mp h

/-- Cambia el signo de las dos funciones conservando la ley del par. -/
def negativo : DatosChatterjee S where
  p := d.p
  noNeg := d.noNeg
  sim := d.sim
  masa := d.masa
  F := fun x y => -d.F x y
  anti x y := by rw [d.anti x y]
  f := fun x => -d.f x
  regresion x := by simp only [mul_neg, sum_neg_distrib, d.regresion]

private theorem negativo_varianza (C : ℝ) (hv : d.varianzaAcotada C) :
    d.negativo.varianzaAcotada C := by
  intro x
  convert hv x using 1
  apply sum_congr rfl
  intro y _
  dsimp [negativo]
  rw [show -d.f x - -d.f y = -(d.f x - d.f y) by ring, neg_mul_neg]

/-- Cota de la función generadora de momentos del lema 4.2 para todo parámetro real. -/
theorem mgf_le (C : ℝ) (hv : d.varianzaAcotada C) (s : ℝ) :
    d.mgf s ≤ Real.exp (C * s ^ 2 / 2) := by
  rcases le_total 0 s with hs | hs
  · exact d.mgf_parametro_noNeg C hv s hs
  · simpa [mgf, marginal, negativo, neg_sq] using
      d.negativo.mgf_parametro_noNeg C (d.negativo_varianza C hv) (-s) (neg_nonneg.mpr hs)

/-- Probabilidad del suceso |f(X)| ≥ t, incluyendo el umbral. -/
noncomputable def cola (t : ℝ) : ℝ := ∑ x, if t ≤ |d.f x| then d.marginal x else 0

private theorem markov_bilateral (t s : ℝ) (hs : 0 ≤ s) :
    d.cola t * Real.exp (s * t) ≤ d.mgf s + d.mgf (-s) := by
  simp only [cola, mgf, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : t ≤ |d.f x|
  · rw [if_pos hx, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (d.marginal_noNeg x)
    rcases le_abs.mp hx with h | h
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs)).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have he : Real.exp (s * t) ≤ Real.exp (-s * d.f x) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left h hs]
      exact he.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  · rw [if_neg hx, zero_mul]
    exact add_nonneg (mul_nonneg (d.marginal_noNeg x) (Real.exp_nonneg _))
      (mul_nonneg (d.marginal_noNeg x) (Real.exp_nonneg _))

/-- Cota bilateral de Chatterjee, lema 4.2. -/
theorem cola_le (C : ℝ) (hC : 0 < C) (hv : d.varianzaAcotada C) (t : ℝ) (ht : 0 ≤ t) :
    d.cola t ≤ 2 * Real.exp (-(t ^ 2) / (2 * C)) := by
  let s := t / C
  have h := d.markov_bilateral t s (div_nonneg ht hC.le)
  have h' := add_le_add (d.mgf_le C hv s) (d.mgf_le C hv (-s))
  rw [neg_sq, ← two_mul] at h'
  calc
    _ ≤ (2 * Real.exp (C * s ^ 2 / 2)) / Real.exp (s * t) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (h.trans h')
    _ = _ := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      dsimp [s]
      field_simp
      ring

/-- Si C = 0, la función f es cero en cada estado de probabilidad positiva. -/
theorem valor_cero_de_varianza_cero (hv : d.varianzaAcotada 0) (x : S)
    (hx : 0 < d.marginal x) : d.f x = 0 := by
  have hrow (z : S) : (∑ y, d.p z y * d.F z y * (d.f z - d.f y)) ≤ 0 := by
    calc
      _ ≤ ∑ y, d.p z y * |(d.f z - d.f y) * d.F z y| := by
        apply sum_le_sum
        intro y _
        rw [mul_assoc, mul_comm (d.F z y)]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (d.noNeg z y)
      _ ≤ 0 := by simpa using hv z
  have hmoment : (∑ z, d.marginal z * d.f z * d.f z) ≤ 0 := by
    rw [d.simetrizacion d.f]
    exact div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun z _ => hrow z) (by norm_num)
  have hterm (z : S) : 0 ≤ d.marginal z * d.f z * d.f z := by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (d.marginal_noNeg z) (sq_nonneg _)
  have hpoint := (single_le_sum (f := fun z => d.marginal z * d.f z * d.f z)
    (fun z _ => hterm z) (mem_univ x)).trans hmoment
  have hzero := le_antisymm hpoint (hterm x)
  rcases mul_eq_zero.mp hzero with h | h
  · exact (mul_eq_zero.mp h).resolve_left hx.ne'
  · exact h

theorem cola_cero_de_varianza_cero (hv : d.varianzaAcotada 0) (t : ℝ) (ht : 0 < t) :
    d.cola t = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases hx : d.marginal x = 0
  · simp [hx]
  · have hf := d.valor_cero_de_varianza_cero hv x (lt_of_le_of_ne (d.marginal_noNeg x) (Ne.symm hx))
    simp [hf, not_le.mpr ht]

end DatosChatterjee
end Erdos725.Articulo1
