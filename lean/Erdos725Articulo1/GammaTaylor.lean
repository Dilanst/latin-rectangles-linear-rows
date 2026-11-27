import Erdos725Articulo1.GammaMenores

open Finset MeasureTheory Set

namespace Erdos725.Articulo1

private noncomputable def mGamma (K l : ℕ) : ℝ := (K : ℝ)^l*(K-l).factorial/K.factorial

private theorem mGamma_cero (K : ℕ) : mGamma K 0 = 1 := by
  simp [mGamma, Nat.factorial_ne_zero]

private theorem mGamma_sucesor (K l : ℕ) (hl : l < K) :
    mGamma K (l+1) = mGamma K l * K / ((K : ℝ)-l) := by
  have hstep : K-l = K-(l+1)+1 := by omega
  have hf : (K-l).factorial = (K-l)*(K-(l+1)).factorial := by
    conv_lhs => rw [hstep, Nat.factorial_succ]
    rw [← hstep]
  have hd : 0 < (K : ℝ)-l := sub_pos.mpr (by exact_mod_cast hl)
  simp only [mGamma, hf, Nat.cast_mul, Nat.cast_sub hl.le, pow_succ]
  field_simp

theorem integrable_gamma_potencia {K l : ℕ} (hl : l ≤ K) : IntegrableOn (fun t : ℝ =>
    ((K : ℝ)/t)^l * (Real.exp (-t) * t^K/K.factorial)) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^(K-l)) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show 0 < ((K-l : ℕ) : ℝ)+1 by positivity)
  apply IntegrableOn.congr_fun (hi.const_mul ((K : ℝ)^l/K.factorial)) _ measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only
  rw [div_pow, show t^K = t^(K-l)*t^l by rw [← pow_add,Nat.sub_add_cancel hl]]
  field_simp

/-- Integración término a término de un polinomio en K/T de grado a lo sumo K. -/
theorem mediaGamma_polinomio {K : ℕ} (s : Finset ℕ) (a : ℕ → ℝ) (hs : ∀ l ∈ s, l ≤ K) :
    mediaGamma K (fun t => ∑ l ∈ s, a l*((K : ℝ)/t)^l) =
      ∑ l ∈ s, a l*((K : ℝ)^l*(K-l).factorial/K.factorial) := by
  unfold mediaGamma
  simp only [sum_mul, mul_assoc]
  rw [integral_finset_sum s (fun l hl => (integrable_gamma_potencia (hs l hl)).const_mul _)]
  apply sum_congr rfl
  intro l hl
  rw [integral_const_mul]
  exact congrArg (a l * ·) (momento_gamma K l (hs l hl))

private theorem binomio_centrado (K j : ℕ) (t : ℝ) : ((K : ℝ)/t-1)^j =
    ∑ l ∈ range (j+1), ((-1:ℝ)^(j-l)*j.choose l)*((K : ℝ)/t)^l := by
  rw [sub_eq_add_neg, add_pow]
  apply sum_congr rfl
  intro l _
  ring

theorem integrable_gamma_centrada {K j : ℕ} (hj : j ≤ K) : IntegrableOn (fun t : ℝ =>
    ((K : ℝ)/t-1)^j * (Real.exp (-t) * t^K/K.factorial)) (Ioi 0) := by
  simp only [binomio_centrado, sum_mul, mul_assoc]
  exact integrable_finset_sum _ (fun l hl =>
    ((integrable_gamma_potencia (K := K) (l := l) (le_trans (by have := mem_range.mp hl; omega) hj)).const_mul
      (j.choose l : ℝ)).const_mul ((-1:ℝ)^(j-l)))

theorem mediaGamma_polinomio_centrado {K : ℕ} (s : Finset ℕ) (a : ℕ → ℝ) (hs : ∀ l ∈ s, l ≤ K) :
    mediaGamma K (fun t => ∑ l ∈ s, a l*((K : ℝ)/t-1)^l) =
      ∑ l ∈ s, a l*mediaGamma K (fun t => ((K : ℝ)/t-1)^l) := by
  unfold mediaGamma
  simp only [sum_mul, mul_assoc]
  rw [integral_finset_sum s (fun l hl => (integrable_gamma_centrada (hs l hl)).const_mul _)]
  exact sum_congr rfl (fun _ _ => integral_const_mul _ _)

private theorem centrado_formula {K j : ℕ} (hj : j ≤ K) :
    mediaGamma K (fun t => ((K : ℝ)/t-1)^j) =
      ∑ l ∈ range (j+1), ((-1:ℝ)^(j-l) * j.choose l) * mGamma K l := by
  simp_rw [binomio_centrado]
  exact mediaGamma_polinomio _ _ (fun l hl => le_trans (by have := mem_range.mp hl; omega) hj)

/-- Los cuatro momentos centrados usados en la media de Taylor del apéndice. -/
theorem momentos_gamma_centrados (K : ℕ) (hK : 4 ≤ K) :
    mediaGamma K (fun t => (K : ℝ)/t-1) = 0 ∧
    mediaGamma K (fun t => ((K : ℝ)/t-1)^2) = 1/((K : ℝ)-1) ∧
    mediaGamma K (fun t => ((K : ℝ)/t-1)^3) = 4/(((K : ℝ)-1)*(K-2)) ∧
    mediaGamma K (fun t => ((K : ℝ)/t-1)^4) = 3*((K : ℝ)+6)/(((K : ℝ)-1)*(K-2)*(K-3)) := by
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have h0 : (0 : ℝ) < K := by linarith
  have h1 : 0 < (K : ℝ)-1 := by linarith
  have h2 : 0 < (K : ℝ)-2 := by linarith
  have h3 : 0 < (K : ℝ)-3 := by linarith
  have hm1 : mGamma K 1 = 1 := by
    rw [mGamma_sucesor K 0 (by omega), mGamma_cero]
    simp [h0.ne']
  have hm2 : mGamma K 2 = K/((K:ℝ)-1) := by
    rw [mGamma_sucesor K 1 (by omega),hm1]; norm_num
  have hm3 : mGamma K 3 = (K:ℝ)^2/(((K:ℝ)-1)*(K-2)) := by
    rw [mGamma_sucesor K 2 (by omega),hm2]; push_cast; field_simp
  have hm4 : mGamma K 4 = (K:ℝ)^3/(((K:ℝ)-1)*(K-2)*(K-3)) := by
    rw [mGamma_sucesor K 3 (by omega),hm3]; push_cast; field_simp
  have c1 := centrado_formula (K:=K) (j:=1) (by omega)
  have c2 := centrado_formula (K:=K) (j:=2) (by omega)
  have c3 := centrado_formula (K:=K) (j:=3) (by omega)
  have c4 := centrado_formula (K:=K) (j:=4) (by omega)
  norm_num [sum_range_succ, Nat.choose, mGamma_cero,hm1,hm2,hm3,hm4] at c1 c2 c3 c4
  refine ⟨c1, c2.trans ?_, c3.trans ?_, c4.trans ?_⟩ <;> field_simp <;> ring

/-- Control numérico de las contribuciones cúbica y cuártica, uniforme para K ≥ 8. -/
theorem cota_momentos_superiores_gamma (K : ℕ) (hK : 8 ≤ K) :
    |mediaGamma K (fun t => ((K : ℝ)/t-1)^3)| + mediaGamma K (fun t => ((K : ℝ)/t-1)^4) ≤
      64 / (K : ℝ)^2 := by
  obtain ⟨_,_,h3,h4⟩ := momentos_gamma_centrados K (by omega)
  rw [h3,h4]
  let N := (K : ℝ)
  have hN : 8 ≤ N := by dsimp [N]; exact_mod_cast hK
  have h0 : 0 < N := by linarith
  have h1 : 0 < N-1 := by linarith
  have h2 : 0 < N-2 := by linarith
  have h3' : 0 < N-3 := by linarith
  change |4/((N-1)*(N-2))| + 3*(N+6)/((N-1)*(N-2)*(N-3)) ≤ 64/N^2
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 4/((N/2)*(N/2)) + 3*(2*N)/((N/2)*(N/2)*(N/2)) := by gcongr <;> linarith
    _ = _ := by field_simp; ring

end Erdos725.Articulo1
