import Erdos725Articulo1.AplicacionesLi

open Finset Matrix

namespace Erdos725.Articulo1

/-- Tercera cota de la Proposición 7.1, utilizada en 8.1 [varianza_b.tex:28–35]. -/
def MediaTrazaLineal : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ nV : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, nV ≤ n → 1 ≤ m →
    (m:ℝ) ≤ c*n → |mediaLat m n (fun σ => (((Centrada σ)ᵀ*Centrada σ)^2).trace) -
      2*(Razon m n)^2/n| ≤ C/(n:ℝ)^((3:ℝ)/2)

private theorem agrega_media {m n : ℕ} (f : (Fin m → Equiv.Perm (Fin n)) → ℝ) :
    mediaLat m n f = ∑ R : ↥(Lat m n), (1/(L m n:ℝ))*f R.val := by
  rw [media_subtipo, ← mul_sum]; ring

private theorem masa_total {m n : ℕ} (h : m ≤ n) :
    ∑ _R : ↥(Lat m n), 1/(L m n : ℝ) = 1 := by
  have hp : (0:ℝ) < L m n := by exact_mod_cast L_pos m n h
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (L m n : ℝ)*(1/L m n) = 1
  field_simp

/-- Traslación exacta del segundo momento a la densidad m²/n. -/
theorem media_codigo_trasladada {m n : ℕ} (hm : m < n) (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    mediaLat m n (fun σ => ((Codigo σ i j:ℝ)-(m:ℝ)^2/n)^2) =
      mediaLat m n (fun σ => ((Codigo σ i j:ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) +
      (m*((n:ℝ)-m)/(n*(n-1)))^2 := by
  let a := m*((m:ℝ)-1)/((n:ℝ)-1)
  let b := (m:ℝ)^2/n
  let u := m*((n:ℝ)-m)/(n*(n-1))
  let p := 1/(L m n:ℝ)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n:ℝ)-1 := by have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hab : b=a+u := by dsimp [a,b,u]; field_simp; ring
  have hsum : (∑ _R : ↥(Lat m n), p) = 1 := masa_total hm.le
  have hav : (∑ R : ↥(Lat m n), p*((Codigo R.val i j:ℝ)-a)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul, ← mul_sum]
    have hh := media_codigo i j hij hm.le
    change 1/(L m n:ℝ)*_ - a = 0
    rw [one_div, mul_comm]; exact sub_eq_zero.mpr hh
  rw [agrega_media, agrega_media]
  change (∑ R : ↥(Lat m n), p*((Codigo R.val i j:ℝ)-b)^2) = _ + u^2
  have he (R : ↥(Lat m n)) : p*((Codigo R.val i j:ℝ)-b)^2 =
      p*((Codigo R.val i j:ℝ)-a)^2 - (2*u)*(p*((Codigo R.val i j:ℝ)-a))+p*u^2 := by rw [hab]; ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ (2*u), hav, mul_zero,
    sub_zero, ← sum_mul, hsum, one_mul]
  rfl

/-- Paso 7, de la primera estimación de 7.1 a la energía total. -/
theorem energia_lineal_de_codigo {m n : ℕ} {C : ℝ} (hn : 2 ≤ n) (hm : m < n) (hC : 0 ≤ C)
    (hvar : ∀ i j : Fin n, i ≠ j →
      |mediaLat m n (fun σ => ((Codigo σ i j:ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) -
        n*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2| ≤ C*Real.sqrt n) :
    |mediaLat m n Energia - (n:ℝ)^3*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2| ≤
      (C+2)*(n:ℝ)^2*Real.sqrt n := by
  let t := ((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2
  let u := m*((n:ℝ)-m)/(n*(n-1))
  let A := (n:ℝ)*t
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm' : (m:ℝ)<n := by exact_mod_cast hm
  have hm1 : (m:ℝ)≤n-1 := by
    have hz : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith
  have ht : (m:ℝ)/n ≤ 1 := (div_le_one hn0).mpr hm'.le
  have ht0 : (0:ℝ) ≤ m/n := by positivity
  have ht' : t ≤ 1 := by
    dsimp [t]
    have h1 : ((m:ℝ)/n)^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht)]
    have h2 : (1-(m:ℝ)/n)^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht)]
    simpa only [one_mul] using mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
  have hu0 : 0 ≤ u := by dsimp [u]; positivity [sub_nonneg.mpr hm'.le, show 0 ≤ (n:ℝ)-1 by linarith]
  have hu1 : u ≤ 1 := by
    apply (div_le_one (mul_pos hn0 (show 0 < (n:ℝ)-1 by linarith))).mpr
    calc
      _ ≤ ((n:ℝ)-1)*n := mul_le_mul hm1 (by linarith) (sub_nonneg.mpr hm'.le) (by linarith)
      _ = _ := mul_comm _ _
  have hq : u^2 ≤ 1 := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  let Z (i j : Fin n) := mediaLat m n (fun σ => ((Codigo σ i j:ℝ)-(m:ℝ)^2/n)^2)
  have herr (i j : Fin n) (hij : i≠j) : |Z i j-A| ≤ C*Real.sqrt n + 1 := by
    dsimp [Z]; rw [media_codigo_trasladada hm hn i j hij]
    have hv := abs_le.mp (hvar i j hij)
    change -_ ≤ _ - _ ∧ _ ≤ _ at hv
    apply abs_le.mpr
    dsimp [A,t,u] at *
    constructor <;> linarith [sq_nonneg (m*((n:ℝ)-m)/(n*(n-1)))]
  have hF : mediaLat m n Energia = ∑ i, ∑ j ∈ univ.erase i, Z i j := by
    simp only [Z, agrega_media, Energia, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hsz (z : ℝ) : (∑ i : Fin n, ∑ _j ∈ univ.erase i, z) = n*((n:ℝ)-1)*z := by
    simp [card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hF' : |mediaLat m n Energia - n*((n:ℝ)-1)*A| ≤ n*((n:ℝ)-1)*(C*Real.sqrt n+1) := by
    rw [hF, ← hsz A, ← hsz (C*Real.sqrt n+1), ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => herr i j (ne_of_mem_erase hj).symm)
  have hs : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr (by linarith)
  have hshift : |n*((n:ℝ)-1)*A - (n:ℝ)^3*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2| ≤ (n:ℝ)^2 := by
    have he : n*((n:ℝ)-1)*A - (n:ℝ)^3*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2 = -((n:ℝ)^2*t) := by dsimp [A,t]; ring
    rw [he,abs_neg,abs_of_nonneg (by dsimp [t]; positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) ht'
  calc
    _ ≤ |mediaLat m n Energia - n*((n:ℝ)-1)*A| + _ := abs_sub_le _ _ _
    _ ≤ n*((n:ℝ)-1)*(C*Real.sqrt n+1)+(n:ℝ)^2 := add_le_add hF' hshift
    _ ≤ (n:ℝ)^2*(C*Real.sqrt n+1)+(n:ℝ)^2 := by gcongr; nlinarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))]

/-- Traslado de la energía a la traza con los mismos cuantificadores, incluso para m=1. -/
theorem media_traza_de_varianza
    (hV : ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 2 ≤ m →
      (m:ℝ) ≤ c*n → ∀ i j : Fin n, i≠j →
      |mediaLat m n (fun σ => ((Codigo σ i j:ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) -
        n*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2| ≤ C*Real.sqrt n) : MediaTrazaLineal := by
  intro c hc hc1
  obtain ⟨N,C,hC,hV⟩ := hV c hc hc1
  refine ⟨max N 2, (C+3)/(1-c)^4, by positivity, ?_⟩
  intro n m hn hm hmc
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hm' : m<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc1) hn0] : c*n < (n:ℝ))
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm')
  have hroot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hvar (i j : Fin n) (hij : i≠j) :
      |mediaLat m n (fun σ => ((Codigo σ i j:ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) -
        n*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2| ≤ (C+1)*Real.sqrt n := by
    by_cases hm2 : 2 ≤ m
    case pos => exact (hV n m ((le_max_left _ _).trans hn) hm2 hmc i j hij).trans (by nlinarith [Real.sqrt_nonneg (n:ℝ)])
    have hm1 : m = 1 := by omega
    subst m
    have hz := varianza_codigo_cota i j hij (m:=1) le_rfl hm'
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, zero_div, sub_zero] at hz ⊢
    have hpos : 0 ≤ mediaLat 1 n (fun σ => (Codigo σ i j:ℝ)^2) := by
      rw [agrega_media]; positivity
    have he := le_antisymm hz hpos
    rw [he, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have ht : (1/(n:ℝ)) ≤ 1 := (div_le_one hn0).mpr hn1
    have hs : (1-1/(n:ℝ))^2 ≤ 1 := by nlinarith [mul_nonneg (by positivity : 0≤1/(n:ℝ)) (sub_nonneg.mpr ht)]
    have hid : (n:ℝ)*(1/(n:ℝ))^2 = 1/n := by field_simp
    rw [hid]
    exact (mul_le_one₀ ht (sq_nonneg _) hs).trans (by nlinarith [mul_nonneg hC (Real.sqrt_nonneg (n:ℝ))])
  have hF := energia_lineal_de_codigo hn2 hm' (C:=C+1) (by linarith) hvar
  have heq : mediaLat m n (fun σ => (((Centrada σ)ᵀ*Centrada σ)^2).trace) =
      (Razon m n)^2/n + mediaLat m n Energia / ((n:ℝ)-m)^4 := by
    have htr (R : ↥(Lat m n)) := traza_gram_cuadrado (mem_filter.mp R.property).2 hm'
    simp only [agrega_media, htr, mul_add, sum_add_distrib, ← sum_mul, masa_total hm'.le, one_mul]
    rw [sum_div]
    congr 1
    exact sum_congr rfl fun R _ => by ring
  have hid : (n:ℝ)^3*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2 / ((n:ℝ)-m)^4 = (Razon m n)^2/n := by
    unfold Razon; field_simp
  rw [heq, show (Razon m n)^2/n + mediaLat m n Energia/((n:ℝ)-m)^4 - 2*(Razon m n)^2/n =
      (mediaLat m n Energia - (n:ℝ)^3*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2)/((n:ℝ)-m)^4 by rw [sub_div,hid]; ring,
    abs_div, abs_of_nonneg (pow_nonneg hd.le 4)]
  have hcpos : 0 < 1-c := sub_pos.mpr hc1
  have hd' : (1-c)*n≤ (n:ℝ)-m := by linarith
  have hNF : (n:ℝ)^((3:ℝ)/2) = n*Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hn0,Real.rpow_one]
  calc
    _ ≤ ((C+1+2)*(n:ℝ)^2*Real.sqrt n)/((n:ℝ)-m)^4 := div_le_div_of_nonneg_right hF (by positivity)
    _ ≤ ((C+1+2)*(n:ℝ)^2*Real.sqrt n)/((1-c)*n)^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    _ = _ := by
      rw [hNF]
      have hr : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
      field_simp
      ring_nf
      all_goals rw [Real.sq_sqrt hn0.le]

end Erdos725.Articulo1
