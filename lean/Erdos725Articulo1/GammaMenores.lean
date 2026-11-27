import Erdos725Articulo1.Enunciados

open Finset Matrix MeasureTheory Set

namespace Erdos725.Articulo1

variable {K : ℕ}

/-- Suma de los menores con columnas I. Cada biyección parcial aparece (K−|I|)! veces
al recorrer las permutaciones completas. -/
noncomputable def sumaMenores (b : Matrix (Fin K) (Fin K) ℝ) (I : Finset (Fin K)) : ℝ :=
  (∑ σ : Equiv.Perm (Fin K), ∏ j ∈ I, b (σ j) j) / (K-I.card).factorial

/-- Polinomio ℛ_b de la identidad (F1). -/
noncomputable def polinomioMenores (b : Matrix (Fin K) (Fin K) ℝ) (z : ℝ) : ℝ :=
  ∑ I : Finset (Fin K), z^I.card * sumaMenores b I

/-- Esperanza para la densidad gamma de parámetro K+1 y tasa uno. -/
noncomputable def mediaGamma (K : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, f t * (Real.exp (-t) * t^K / K.factorial)

private theorem integral_gamma_nat (j : ℕ) :
    ∫ t in Ioi 0, Real.exp (-t)*t^j = j.factorial := by
  have h := Real.Gamma_eq_integral (show (0:ℝ) < j+1 by positivity)
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simpa only [Real.rpow_natCast] using h.symm

private theorem integrable_gamma_nat (j : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^j) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (show (0:ℝ) < j+1 by positivity)

private theorem potencia_densidad (K l : ℕ) (hl : l ≤ K) (t : ℝ) (ht : 0 < t) :
    ((K : ℝ)/t)^l * (Real.exp (-t)*t^K/K.factorial) =
      ((K : ℝ)^l/K.factorial) * (Real.exp (-t)*t^(K-l)) := by
  rw [div_pow, show t^K = t^(K-l)*t^l by rw [← pow_add, Nat.sub_add_cancel hl]]
  field_simp

theorem momento_gamma (K l : ℕ) (hl : l ≤ K) : mediaGamma K (fun t => ((K : ℝ)/t)^l) =
    (K : ℝ)^l * (K-l).factorial / K.factorial := by
  unfold mediaGamma
  rw [setIntegral_congr_fun measurableSet_Ioi (potencia_densidad K l hl),
    integral_const_mul, integral_gamma_nat]
  ring

theorem permanente_suma_menores (b : Matrix (Fin K) (Fin K) ℝ) :
    (U K + b).permanent = ∑ I : Finset (Fin K),
      (1/(K : ℝ))^(K-I.card) * (K-I.card).factorial * sumaMenores b I := by
  classical
  rw [Matrix.permanent]
  have hentry (σ : Equiv.Perm (Fin K)) (j : Fin K) :
      (U K+b) (σ j) j = b (σ j) j + 1/(K:ℝ) := by simp [U,add_comm]
  simp_rw [hentry, Fintype.prod_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  have hf : 0 < ((K-I.card).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  simp only [prod_const, card_compl, Fintype.card_fin, ← sum_mul, sumaMenores]
  field_simp

/-- Identidad exacta (F1), para una matriz real de cualquier orden positivo [ap_colas.tex]. -/
theorem F1_gamma_permanente (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0 < K) :
    (K : ℝ)^K * D.permanent / K.factorial = mediaGamma K (fun t => polinomioMenores (D-U K) (K/t)) := by
  let b := D-U K
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hcard (I : Finset (Fin K)) : I.card ≤ K := by simpa using card_le_univ I
  have hterm (I : Finset (Fin K)) (t : ℝ) (ht : 0 < t) :
      (((K : ℝ)/t)^I.card * sumaMenores b I) * (Real.exp (-t)*t^K/K.factorial) =
        (((K : ℝ)^I.card/K.factorial) * sumaMenores b I) * (Real.exp (-t)*t^(K-I.card)) := by
    linear_combination (norm := ring_nf) sumaMenores b I * potencia_densidad K I.card (hcard I) t ht
  have he : D = U K + b := by dsimp [b]; abel
  conv_lhs => rw [he, permanente_suma_menores]
  unfold mediaGamma polinomioMenores
  simp only [sum_mul, mul_sum, sum_div]
  change _ = ∫ t in Ioi 0, ∑ I : Finset (Fin K),
    (((K : ℝ)/t)^I.card*sumaMenores b I)*(Real.exp (-t)*t^K/K.factorial)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => sum_congr rfl (fun I _ => hterm I t ht)),
    integral_finset_sum univ (fun I _ => (integrable_gamma_nat (K-I.card)).const_mul _)]
  apply sum_congr rfl
  intro I _
  rw [integral_const_mul, integral_gamma_nat]
  rw [show (K:ℝ)^K = (K:ℝ)^(K-I.card)*(K:ℝ)^I.card by rw [← pow_add, Nat.sub_add_cancel (hcard I)]]
  rw [div_pow, one_pow]
  field_simp

end Erdos725.Articulo1
