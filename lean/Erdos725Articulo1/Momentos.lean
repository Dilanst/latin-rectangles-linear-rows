import Erdos725Articulo1.Concentracion
import Erdos725Articulo1.Matrices

open Finset MeasureTheory Set Matrix

namespace Erdos725.Articulo1

variable {S : Type*} [Fintype S]

private noncomputable def integrandoUmbral (w z : ℝ) : ℝ → ℝ :=
  (Ioc 0 |z|).indicator (fun t => (4 * w) * t ^ 3)

private theorem integrable_umbral (w z : ℝ) : Integrable (integrandoUmbral w z) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact (show Continuous (fun t : ℝ => (4 * w) * t ^ 3) by fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

private theorem integral_umbral (w z : ℝ) :
    ∫ t in Ioi 0, integrandoUmbral w z t = w * z ^ 4 := by
  unfold integrandoUmbral
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun _ h => h.1),
    ← intervalIntegral.integral_of_le (abs_nonneg z), intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num [Even.pow_abs (by decide : Even 4)]
  ring

private theorem cuarto_como_suma_integral (p Z : S → ℝ) :
    (∑ x, p x * Z x ^ 4) = ∫ t in Ioi 0, ∑ x, integrandoUmbral (p x) (Z x) t := by
  rw [integral_finset_sum univ (fun x _ => (integrable_umbral (p x) (Z x)).integrableOn)]
  simp only [integral_umbral]

private theorem suma_integrandos (p Z : S → ℝ) (t : ℝ) (ht : 0 < t) :
    (∑ x, integrandoUmbral (p x) (Z x) t) = 4 * t ^ 3 * ∑ x, if t ≤ |Z x| then p x else 0 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : t ≤ |Z x|
  · simp [integrandoUmbral, Set.indicator, ht, h]
    ring
  · simp [integrandoUmbral, Set.indicator, h]

/-- Identidad exacta del cuarto momento en términos de las probabilidades de cola. -/
theorem cuarto_como_integral (p Z : S → ℝ) :
    (∑ x, p x * Z x ^ 4) = ∫ t in Ioi 0, 4 * t ^ 3 * ∑ x, if t ≤ |Z x| then p x else 0 := by
  rw [cuarto_como_suma_integral]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => suma_integrandos p Z t ht)

/-- Integración de una cota bilateral gaussiana en una ley finita [Proposición 4.3(a)]. -/
theorem cuarto_de_cola (p Z : S → ℝ) (a : ℝ) (ha : 0 < a)
    (hc : ∀ t : ℝ, 0 ≤ t → (∑ x, if t ≤ |Z x| then p x else 0) ≤ 2 * Real.exp (-a * t ^ 2)) :
    (∑ x, p x * Z x ^ 4) ≤ 4 / a ^ 2 := by
  have hpoly (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast x 3
  have hint : IntegrableOn (fun t : ℝ => 8 * (t ^ 3 * Real.exp (-a * t ^ 2))) (Ioi 0) := by
    apply Integrable.const_mul
    simpa only [hpoly] using integrableOn_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 3)
  have hgauss : (∫ t in Ioi 0, 8 * (t ^ 3 * Real.exp (-a * t ^ 2))) = 4 / a ^ 2 := by
    rw [integral_const_mul]
    have h := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 3) ha
    norm_num [hpoly, Real.rpow_two, Real.rpow_neg ha.le, Real.Gamma_two] at h
    simp only [neg_mul, h]
    ring
  rw [cuarto_como_suma_integral, ← hgauss]
  apply setIntegral_mono_on (integrable_finset_sum _ (fun x _ =>
    (integrable_umbral (p x) (Z x)).integrableOn)) hint measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  rw [suma_integrandos p Z t ht]
  have h := mul_le_mul_of_nonneg_left (hc t ht.le) (show 0 ≤ 4 * t ^ 3 by positivity)
  linarith only [h]

/-- Datos de la regresión lineal y del salto de la proposición 4.1. El salto se comprueba en
el soporte de la ley conjunta. -/
structure RegresionLi (S : Type*) [Fintype S] where
  p : S → S → ℝ
  noNeg : ∀ x y, 0 ≤ p x y
  sim : ∀ x y, p x y = p y x
  masa : ∑ x, ∑ y, p x y = 1
  Z : S → ℝ
  centro : ℝ
  tasa : ℝ
  tasa_pos : 0 < tasa
  salto : ∀ x y, 0 < p x y → |Z x - Z y| ≤ 1
  regresion : ∀ x, (∑ y, p x y * (Z x - Z y)) = (∑ y, p x y) * tasa * (Z x - centro)

namespace RegresionLi

variable (r : RegresionLi S)

noncomputable def datos : DatosChatterjee S where
  p := r.p
  noNeg := r.noNeg
  sim := r.sim
  masa := r.masa
  F := fun x y => (r.Z x - r.Z y) / r.tasa
  anti x y := by ring
  f := fun x => r.Z x - r.centro
  regresion x := by
    simp only [mul_div_assoc', ← sum_div, r.regresion]
    field_simp [r.tasa_pos.ne']

theorem varianza_condicional : r.datos.varianzaAcotada (1 / (2 * r.tasa)) := by
  intro x
  have hterm (y : S) : r.p x y * |(r.Z x - r.centro - (r.Z y - r.centro)) *
      ((r.Z x - r.Z y) / r.tasa)| ≤ r.p x y / r.tasa := by
    rcases (r.noNeg x y).eq_or_lt with h | h
    · simp [← h]
    · rw [show r.Z x - r.centro - (r.Z y - r.centro) = r.Z x - r.Z y by ring,
        ← mul_div_assoc, ← sq, abs_of_nonneg (div_nonneg (sq_nonneg _) r.tasa_pos.le),
        ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ r.tasa_pos.le
      have hs := r.salto x y h
      have hh := sq_le_sq₀ (abs_nonneg (r.Z x - r.Z y)) (by norm_num : (0 : ℝ) ≤ 1)
      have hsq := hh.mpr hs
      rw [sq_abs, one_pow] at hsq
      simpa using mul_le_mul_of_nonneg_left hsq (r.noNeg x y)
  calc
    _ ≤ ∑ y, r.p x y / r.tasa := sum_le_sum fun y _ => hterm y
    _ = _ := by
      rw [← sum_div]
      change _ = 2 * (1 / (2 * r.tasa)) * ∑ y, r.p x y
      ring

/-- Cola del codegrado centrado, con tasa λ de la regresión. -/
theorem cola_codegrado (t : ℝ) (ht : 0 ≤ t) :
    r.datos.cola t ≤ 2 * Real.exp (-r.tasa * t ^ 2) := by
  have h := r.datos.cola_le _ (one_div_pos.mpr (mul_pos (by norm_num) r.tasa_pos))
    r.varianza_condicional t ht
  convert h using 2
  congr 1
  field_simp [r.tasa_pos.ne']

theorem cuarto_codegrado : (∑ x, r.datos.marginal x * (r.Z x - r.centro) ^ 4) ≤
    4 / r.tasa ^ 2 := cuarto_de_cola _ _ _ r.tasa_pos r.cola_codegrado

end RegresionLi

private theorem cuarta_resta (x u : ℝ) : (x - u) ^ 4 ≤ 8 * (x ^ 4 + u ^ 4) := by
  have h : 0 ≤ (x + u) ^ 2 * (5 * (x - u) ^ 2 + 2 * (x ^ 2 + u ^ 2)) := by positivity
  linarith only [h]

/-- Cotas numéricas de 4.3(a) para el codegrado centrado y para X₁₂. -/
theorem RegresionLi.cuarto_desplazado (r : RegresionLi S) (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (hr : r.tasa = ((n : ℝ) - 1) / (m * ((n : ℝ) - m))) :
    (∑ x, r.datos.marginal x * (r.Z x - r.centro) ^ 4) ≤
        4 * ((m * ((n : ℝ) - m)) / (n - 1)) ^ 2 ∧
    4 * ((m * ((n : ℝ) - m)) / (n - 1)) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    (∑ x, r.datos.marginal x *
        (r.Z x - r.centro - m * ((n : ℝ) - m) / (n * ((n : ℝ) - 1))) ^ 4) ≤ 9 * (n : ℝ) ^ 2 := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let u := (m * ((n : ℝ) - m)) / (n * ((n : ℝ) - 1))
  have hprod : (m : ℝ) * (n - m) ≤ n * (n - 1) / 2 := by
    nlinarith only [sq_nonneg ((n : ℝ) - 2 * m), mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
      (show 0 ≤ (n : ℝ) - 2 by linarith)]
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 1 / 2 := by
    apply (div_le_iff₀ (show 0 < (n : ℝ) * (n - 1) by positivity)).mpr
    linarith
  have hratio : (m * ((n : ℝ) - m)) / (n - 1) ≤ n / 2 := by
    apply (div_le_iff₀ hn1).mpr
    linarith
  have h1 := r.cuarto_codegrado
  have heq : 4 / r.tasa ^ 2 = 4 * ((m * ((n : ℝ) - m)) / (n - 1)) ^ 2 := by
    rw [hr]
    field_simp
  rw [heq] at h1
  have h2 : 4 * ((m * ((n : ℝ) - m)) / (n - 1)) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (m * ((n : ℝ) - m)) / (n - 1) by positivity) hratio 2
    linarith
  refine ⟨h1, h2, ?_⟩
  have h4 : u ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hu hu' 4
  have hp : ∑ x, r.datos.marginal x = 1 := r.masa
  calc
    _ ≤ ∑ x, r.datos.marginal x * (8 * ((r.Z x - r.centro) ^ 4 + u ^ 4)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cuarta_resta _ _) (r.datos.marginal_noNeg x)
    _ = 8 * ∑ x, (r.datos.marginal x * (r.Z x - r.centro) ^ 4 + r.datos.marginal x * u ^ 4) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = 8 * ((∑ x, r.datos.marginal x * (r.Z x - r.centro) ^ 4) + u ^ 4) := by
      rw [sum_add_distrib, ← sum_mul, hp, one_mul]
    _ ≤ _ := by nlinarith only [h1.trans h2, h4, sq_nonneg ((n : ℝ) - 1), hn]

/-- Cauchy–Schwarz para el agregado F de todos los pares considerados en 4.3(b). -/
theorem segundo_agregado {J : Type*} (I : Finset J) (p : S → ℝ) (hp : ∀ x, 0 ≤ p x)
    (X : J → S → ℝ) (n : ℕ) (hI : (I.card : ℝ) ≤ n ^ 2)
    (hX : ∀ j ∈ I, (∑ x, p x * X j x ^ 4) ≤ 9 * (n : ℝ) ^ 2) :
    (∑ x, p x * (∑ j ∈ I, X j x ^ 2) ^ 2) ≤ 9 * (n : ℝ) ^ 6 := by
  calc
    _ ≤ ∑ x, p x * (I.card * ∑ j ∈ I, X j x ^ 4) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      calc
        _ ≤ (I.card : ℝ) * ∑ j ∈ I, (X j x ^ 2) ^ 2 :=
          sq_sum_le_card_mul_sum_sq (s := I) (f := fun j => X j x ^ 2)
        _ = _ := by
          congr 1
          apply sum_congr rfl
          intro j _
          ring
    _ = I.card * ∑ j ∈ I, ∑ x, p x * X j x ^ 4 := by
      conv_rhs => rw [sum_comm]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum]
      ring
    _ ≤ I.card * ∑ _j ∈ I, 9 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hX) (by positivity)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((n : ℝ) ^ 2) * (((n : ℝ) ^ 2) * (9 * (n : ℝ) ^ 2)) := by gcongr
        _ = _ := by ring

/-- La cota de 4.3(c), escrita con d = n − m y g = m/d. -/
theorem segundo_epsilon (p F : S → ℝ) (hp : ∀ x, 0 ≤ p x) (hmasa : ∑ x, p x = 1)
    (n m : ℕ) (hmn : m < n) (c : ℝ) (hc : c < 1) (hmc : (m : ℝ) ≤ c * n)
    (hF : (∑ x, p x * F x ^ 2) ≤ 9 * (n : ℝ) ^ 6) :
    (∑ x, p x * (((m / ((n : ℝ) - m)) ^ 2 / n) + F x / ((n : ℝ) - m) ^ 4) ^ 2) ≤
      (2 * c ^ 4 / (1 - c) ^ 4 + 18 / (1 - c) ^ 8) / (n : ℝ) ^ 2 := by
  let d := (n : ℝ) - m
  let g := (m : ℝ) / d
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hmn)
  have hc' : 0 < 1 - c := by linarith
  have hcn : 0 ≤ c := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg m) hmc) hn
  have hden : (1 - c) * n ≤ d := by dsimp [d]; linarith
  have hg : g ≤ c / (1 - c) := by
    apply (div_le_div_iff₀ hd hc').mpr
    dsimp [d]
    linarith
  have hg0 : 0 ≤ g := div_nonneg (Nat.cast_nonneg _) hd.le
  calc
    _ ≤ ∑ x, p x * (2 * (g ^ 4 / n ^ 2) + 2 * (F x ^ 2 / d ^ 8)) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      change (g ^ 2 / n + F x / d ^ 4) ^ 2 ≤ _
      have h := sq_nonneg (g ^ 2 / n - F x / d ^ 4)
      ring_nf at h ⊢
      linarith
    _ = 2 * (g ^ 4 / n ^ 2) + 2 * ((∑ x, p x * F x ^ 2) / d ^ 8) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hmasa, one_mul]
      congr 1
      rw [← mul_div_assoc, mul_sum, sum_div]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ 2 * ((c / (1 - c)) ^ 4 / n ^ 2) + 2 * ((9 * (n : ℝ) ^ 6) / (((1 - c) * n) ^ 8)) := by
      gcongr
    _ = _ := by
      field_simp
      ring

/-- La variable desplazada de 4.3(a) es el codegrado menos m²/n. -/
theorem cuarto_codigo_menos_densidad {m n : ℕ} (r : RegresionLi ↥(Lat m n))
    (i j : Fin n) (hm : 1 ≤ m) (hmn : m < n)
    (hZ : ∀ R, r.Z R = (Codigo R.val i j : ℝ))
    (hcentro : r.centro = m * ((m : ℝ) - 1) / ((n : ℝ) - 1))
    (hr : r.tasa = ((n : ℝ) - 1) / (m * ((n : ℝ) - m))) :
    (∑ R : ↥(Lat m n), r.datos.marginal R * ((Codigo R.val i j : ℝ) - (m : ℝ) ^ 2 / n) ^ 4) ≤
      9 * (n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hnR (R : ↥(Lat m n)) : r.Z R - r.centro - m * ((n : ℝ) - m) / (n * ((n : ℝ) - 1)) =
      (Codigo R.val i j : ℝ) - (m : ℝ) ^ 2 / n := by
    rw [hZ, hcentro]
    field_simp
    ring
  simpa only [hnR] using (r.cuarto_desplazado m n hm hmn hr).2.2

/-- Especialización de 4.3(b) a la energía de los rectángulos latinos. -/
theorem segundo_energia {m n : ℕ} (p : ↥(Lat m n) → ℝ) (hp : ∀ R, 0 ≤ p R)
    (hX : ∀ i j : Fin n, i ≠ j →
      (∑ R : ↥(Lat m n), p R * ((Codigo R.val i j : ℝ) - (m : ℝ) ^ 2 / n) ^ 4) ≤ 9 * (n : ℝ) ^ 2) :
    (∑ R : ↥(Lat m n), p R * Energia R.val ^ 2) ≤ 9 * (n : ℝ) ^ 6 := by
  let I : Finset (Σ _ : Fin n, Fin n) := univ.sigma (fun i => univ.erase i)
  let X := fun (j : Σ _ : Fin n, Fin n) (R : ↥(Lat m n)) =>
    (Codigo R.val j.1 j.2 : ℝ) - (m : ℝ) ^ 2 / n
  have hcard : (I.card : ℝ) ≤ n ^ 2 := by
    have h : I.card ≤ n * n := by simpa using card_le_univ I
    exact_mod_cast (show I.card ≤ n ^ 2 by simpa [sq] using h)
  have h := segundo_agregado I p hp X n hcard (fun j hj =>
    hX j.1 j.2 (ne_of_mem_erase (mem_sigma.mp hj).2).symm)
  simpa only [I, X, Energia, sum_sigma] using h

/-- Forma matricial de 4.3(c), con ε igual a la traza del cuadrado de la matriz de Gram. -/
theorem segundo_traza {m n : ℕ} (p : ↥(Lat m n) → ℝ) (hp : ∀ R, 0 ≤ p R)
    (hmasa : ∑ R, p R = 1) (hmn : m < n) (c : ℝ) (hc : c < 1) (hmc : (m : ℝ) ≤ c * n)
    (hE : (∑ R : ↥(Lat m n), p R * Energia R.val ^ 2) ≤ 9 * (n : ℝ) ^ 6) :
    (∑ R : ↥(Lat m n), p R * (((Centrada R.val)ᵀ * Centrada R.val) ^ 2).trace ^ 2) ≤
      (2 * c ^ 4 / (1 - c) ^ 4 + 18 / (1 - c) ^ 8) / (n : ℝ) ^ 2 := by
  have h (R : ↥(Lat m n)) := traza_gram_cuadrado (mem_filter.mp R.property).2 hmn
  simp only [h, Razon]
  exact segundo_epsilon p _ hp hmasa n m hmn c hc hmc hE

end Erdos725.Articulo1
