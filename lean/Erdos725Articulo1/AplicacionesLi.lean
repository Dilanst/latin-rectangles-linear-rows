import Erdos725Articulo1.Momentos
import Erdos725Articulo1.MediaCodigo
import Erdos725Articulo1.Fibras
import Erdos725Articulo1.Regresion
import Erdos725Articulo1.VarianzaLi

open Finset Matrix

namespace Erdos725.Articulo1

variable {m n : ℕ}

private theorem mediaLat_pesos (f : (Fin m → Equiv.Perm (Fin n)) → ℝ) :
    mediaLat m n f = ∑ R : ↥(Lat m n), (1 / (L m n : ℝ)) * f R.val := by
  rw [mediaLat, ← mul_sum, sum_coe_sort]
  ring

private theorem suma_pesos (h : m ≤ n) : (∑ _R : ↥(Lat m n), 1 / (L m n : ℝ)) = 1 := by
  have hL : (0 : ℝ) < L m n := by exact_mod_cast L_pos m n h
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (L m n : ℝ) * (1 / (L m n : ℝ)) = 1
  field_simp

private theorem segundo_codigo_de_varianza (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m < n)
    (hvar : mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - m * ((m : ℝ) - 1) / ((n : ℝ) - 1)) ^ 2) ≤
        m * ((m : ℝ) - 1) * (n - m) / (n - 1) ^ 2) :
    mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - (m : ℝ) ^ 2 / n) ^ 2) ≤
      m * ((m : ℝ) - 1) * (n - m) / (n - 1) ^ 2 + (m * ((n : ℝ) - m) / (n * (n - 1))) ^ 2 := by
  let a := m * ((m : ℝ) - 1) / ((n : ℝ) - 1)
  let b := (m : ℝ) ^ 2 / n
  let u := m * ((n : ℝ) - m) / (n * (n - 1))
  let p := 1 / (L m n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hab : b = a + u := by dsimp [a,b,u]; field_simp; ring
  have hmass := suma_pesos hn.le
  have hmean : (∑ R : ↥(Lat m n), p * ((Codigo R.val i j : ℝ) - a)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmass, one_mul, ← mul_sum, p]
    have h := media_codigo i j hij hn.le
    rw [show (1 / (L m n : ℝ)) * (∑ R : ↥(Lat m n), (Codigo R.val i j : ℝ)) = a from by
      rw [one_div, mul_comm]; exact h]
    exact sub_self a
  change mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - b) ^ 2) ≤ _
  rw [mediaLat_pesos] at hvar ⊢
  calc
    _ = ∑ R : ↥(Lat m n), (p * ((Codigo R.val i j : ℝ) - a) ^ 2 -
        2 * u * (p * ((Codigo R.val i j : ℝ) - a)) + p * u ^ 2) := by
      apply sum_congr rfl
      intro R _
      rw [hab]
      dsimp [p]
      ring
    _ = (∑ R : ↥(Lat m n), p * ((Codigo R.val i j : ℝ) - a) ^ 2) + u ^ 2 := by
      have hzero : (∑ R : ↥(Lat m n), 2 * u * (p * ((Codigo R.val i j : ℝ) - a))) = 0 := by
        rw [← mul_sum, hmean, mul_zero]
      rw [sum_add_distrib, sum_sub_distrib, hzero, sub_zero]
      congr 1
      rw [← sum_mul, show (∑ _R : ↥(Lat m n), p) = 1 from hmass, one_mul]
    _ ≤ _ := add_le_add hvar le_rfl

private theorem media_energia_de_varianza (hm : 1 ≤ m) (hn : m < n)
    (hvar : ∀ i j : Fin n, i ≠ j → mediaLat m n (fun σ =>
      ((Codigo σ i j : ℝ) - m * ((m : ℝ) - 1) / ((n : ℝ) - 1)) ^ 2) ≤
      m * ((m : ℝ) - 1) * (n - m) / (n - 1) ^ 2) :
    mediaLat m n Energia ≤ n * m * ((m : ℝ) - 1) * (n - m) / (n - 1) +
      (m : ℝ) ^ 2 * (n - m) ^ 2 / (n * (n - 1)) := by
  let A := m * ((m : ℝ) - 1) * (n - m) / (n - 1) ^ 2 +
    (m * ((n : ℝ) - m) / (n * (n - 1))) ^ 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  calc
    _ = ∑ i, ∑ j ∈ univ.erase i,
        mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - (m : ℝ) ^ 2 / n) ^ 2) := by
      simp only [mediaLat_pesos, Energia, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ i : Fin n, ∑ _j ∈ univ.erase i, A := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j hj
      exact segundo_codigo_de_varianza i j (ne_of_mem_erase hj).symm hm hn
        (hvar i j (ne_of_mem_erase hj).symm)
    _ = _ := by
      simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      dsimp [A]
      field_simp

private theorem media_epsilon_de_energia (hm : 1 ≤ m) (hn : m < n) (hmitad : 2 * m ≤ n)
    (hF : mediaLat m n Energia ≤ n * m * ((m : ℝ) - 1) * (n - m) / (n - 1) +
      (m : ℝ) ^ 2 * (n - m) ^ 2 / (n * (n - 1))) :
    mediaLat m n (fun σ => (((Centrada σ)ᵀ * Centrada σ) ^ 2).trace) ≤
      24 * (m : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
  let d := (n : ℝ) - m
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hm1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hn)
  have hhalf : (2 : ℝ) * m ≤ n := by exact_mod_cast hmitad
  have hdinv : 1 / d ≤ 2 / n := (div_le_div_iff₀ hd hn').mpr (by dsimp [d]; linarith)
  have hratio : (n : ℝ) / (n - 1) ≤ 2 := (div_le_iff₀ hn1).mpr (by linarith)
  have hinv : 1 / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1).mpr (by linarith)
  have htr (R : ↥(Lat m n)) := traza_gram_cuadrado (mem_filter.mp R.property).2 hn
  rw [mediaLat_pesos]
  simp only [htr, mul_add, sum_add_distrib, ← sum_mul, suma_pesos hn.le, one_mul]
  calc
    _ = (m * (1 / d)) ^ 2 / n + mediaLat m n Energia / d ^ 4 := by
      rw [mediaLat_pesos, sum_div]
      congr 1
      · simp [d, Razon, div_eq_mul_inv]
      · apply sum_congr rfl
        intro R _
        ring
    _ ≤ (m * (1 / d)) ^ 2 / n +
        ((n : ℝ) * m * (m - 1) * d / (n - 1) + (m : ℝ) ^ 2 * d ^ 2 / (n * (n - 1))) / d ^ 4 := by
      gcongr
    _ = (m * (1 / d)) ^ 2 / n + n / ((n : ℝ) - 1) * m * (m - 1) * (1 / d) ^ 3 +
        (m : ℝ) ^ 2 / n * (1 / (n - 1)) * (1 / d) ^ 2 := by
      field_simp
      ring
    _ ≤ (m * (2 / (n : ℝ))) ^ 2 / n + 2 * m * m * (2 / (n : ℝ)) ^ 3 +
        (m : ℝ) ^ 2 / n * 1 * (2 / (n : ℝ)) ^ 2 := by
      gcongr
      linarith
    _ = _ := by field_simp; ring

private theorem marginal_concreta (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m < n)
    (R : ↥(Lat m n)) : (regresionLiConcreta i j hij hm hn).datos.marginal R = 1 / (L m n : ℝ) :=
  pesoLi_marginal i R hm hn

/-- Proposición 4.1. Esperanza uniforme de la energía F. -/
theorem media_energia_uniforme (hm : 1 ≤ m) (hn : m < n) :
    mediaLat m n Energia ≤ n * m * ((m : ℝ) - 1) * (n - m) / (n - 1) +
      (m : ℝ) ^ 2 * (n - m) ^ 2 / (n * (n - 1)) :=
  media_energia_de_varianza hm hn (fun i j hij => varianza_codigo_cota i j hij hm hn)

/-- Proposición 4.1. Esperanza uniforme de ε en el rango m ≤ n/2. -/
theorem media_epsilon_uniforme (hm : 1 ≤ m) (hn : m < n) (hmitad : 2 * m ≤ n) :
    mediaLat m n (fun σ => (((Centrada σ)ᵀ * Centrada σ) ^ 2).trace) ≤
      24 * (m : ℝ) ^ 2 / (n : ℝ) ^ 3 :=
  media_epsilon_de_energia hm hn hmitad (media_energia_uniforme hm hn)

/-- Proposición 4.3. Cola bilateral del codegrado para la medida uniforme μₘ. -/
theorem cola_codigo_uniforme (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m < n) (t : ℝ) (ht : 0 ≤ t) :
    mediaLat m n (fun σ => if t ≤ |(Codigo σ i j : ℝ) - m * ((m : ℝ) - 1) / ((n : ℝ) - 1)|
      then 1 else 0) ≤ 2 * Real.exp (-((n : ℝ) - 1) * t ^ 2 / (m * ((n : ℝ) - m))) := by
  let r := regresionLiConcreta i j hij hm hn
  calc
    _ = r.datos.cola t := by
      rw [mediaLat_pesos, DatosChatterjee.cola]
      apply sum_congr rfl
      intro R _
      change _ = if t ≤ |(Codigo R.val i j : ℝ) - m * ((m : ℝ) - 1) / ((n : ℝ) - 1)| then
        (regresionLiConcreta i j hij hm hn).datos.marginal R else 0
      rw [marginal_concreta]
      split <;> simp
    _ ≤ _ := by
      have h := r.cola_codegrado t ht
      convert h using 2
      congr 1
      change _ = -(((n : ℝ) - 1) / (m * ((n : ℝ) - m))) * t ^ 2
      ring

/-- Proposición 4.3(a). Las tres cotas numéricas bajo μₘ. -/
theorem cuarto_codigo_uniforme (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m < n) :
    mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - m * ((m : ℝ) - 1) / ((n : ℝ) - 1)) ^ 4) ≤
        4 * (m * ((n : ℝ) - m) / (n - 1)) ^ 2 ∧
    4 * (m * ((n : ℝ) - m) / (n - 1)) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - (m : ℝ) ^ 2 / n) ^ 4) ≤ 9 * (n : ℝ) ^ 2 := by
  let r := regresionLiConcreta i j hij hm hn
  have hp (R : ↥(Lat m n)) : r.datos.marginal R = 1 / (L m n : ℝ) := marginal_concreta i j hij hm hn R
  have h1 := r.cuarto_desplazado m n hm hn rfl
  have h2 := cuarto_codigo_menos_densidad r i j hm hn (fun _ => rfl) rfl rfl
  simp only [hp] at h1 h2
  simp only [mediaLat_pesos]
  exact ⟨h1.1, h1.2.1, h2⟩

/-- Proposición 4.3(b). Segundo momento de F sobre todos los rectángulos. -/
theorem segundo_energia_uniforme (hm : 1 ≤ m) (hn : m < n) :
    mediaLat m n (fun σ => Energia σ ^ 2) ≤ 9 * (n : ℝ) ^ 6 := by
  rw [mediaLat_pesos]
  apply segundo_energia _ (fun _ => by positivity)
  intro i j hij
  simpa only [mediaLat_pesos] using (cuarto_codigo_uniforme i j hij hm hn).2.2

/-- Proposición 4.3(c). Segundo momento de ε con la constante explícita. -/
theorem segundo_epsilon_uniforme (hm : 1 ≤ m) (hn : m < n) (c : ℝ) (hc : c < 1)
    (hmc : (m : ℝ) ≤ c * n) :
    mediaLat m n (fun σ => (((Centrada σ)ᵀ * Centrada σ) ^ 2).trace ^ 2) ≤
      (2 * c ^ 4 / (1 - c) ^ 4 + 18 / (1 - c) ^ 8) / (n : ℝ) ^ 2 := by
  rw [mediaLat_pesos]
  apply segundo_traza _ (fun _ => by positivity) (suma_pesos hn.le) hn c hc hmc
  simpa only [mediaLat_pesos] using segundo_energia_uniforme hm hn

end Erdos725.Articulo1
