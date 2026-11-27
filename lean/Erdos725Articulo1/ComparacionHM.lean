import Erdos725Articulo1.Normalizaciones

open Finset

namespace Erdos725.Articulo1

private theorem log_resto_cubico {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg h0]; linarith) 2
  norm_num [sum_range_succ, abs_of_nonneg h0] at h
  have h' : x ^ 3 / (1 - x) ≤ 2 * x ^ 3 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ x ^ 3 by positivity) (show 0 ≤ 1 - 2*x by linarith)]
  convert h.trans h' using 2
  ring

private theorem sumas_potencias (n : ℕ) :
    (∑ r ∈ range n, (r : ℝ)) = n * ((n : ℝ) - 1) / 2 ∧
    (∑ r ∈ range n, (r : ℝ) ^ 2) = n * ((n : ℝ) - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

private noncomputable def terminoHM (n i : ℕ) : ℝ :=
  (∑ r ∈ range n, Real.log (1 - (r : ℝ) / (n * ((n : ℝ) - i)))) +
    n / (2 * ((n : ℝ) - i)) - 1 / 2 - ((n : ℝ) - 1) / 2 * Real.log (1 - 1 / (n : ℝ))

private theorem normalizacion_por_terminos (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    Real.log (Atilde k n / Rprima k n) = ∑ i ∈ range k, terminoHM n i := by
  have har : (∑ i ∈ range k, (n : ℝ) / (2 * ((n : ℝ) - i))) =
      n * ((harmonic n : ℝ) - (harmonic (n-k) : ℝ)) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkn : k < n := by omega
      have hd : (n : ℝ) - k ≠ 0 := (sub_pos.mpr (by exact_mod_cast hkn)).ne'
      have hs : n-k = n-(k+1)+1 := by omega
      have hh : (harmonic (n-k) : ℝ) = (harmonic (n-(k+1)) : ℝ) + ((n : ℝ)-k)⁻¹ := by
        conv_lhs => rw [hs, harmonic_succ]
        push_cast
        rw [Nat.cast_sub (by omega : k+1 ≤ n)]
        push_cast
        ring_nf
      rw [sum_range_succ, ih hkn.le, hh]
      field_simp
      ring
  rw [log_Atilde_div_Rprima n k hn hk]
  simp only [terminoHM, sum_sub_distrib, sum_add_distrib, har, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem resto_bloque (n i : ℕ) (hn : 4 ≤ n) (hi : 4 * i ≤ n) :
    let d := (n : ℝ) - i
    |(∑ r ∈ range n, Real.log (1 - (r : ℝ) / (n * d))) +
      n * ((n : ℝ) - 1) / (2 * (n * d)) +
      n * ((n : ℝ) - 1) * (2*n - 1) / (12 * (n * d)^2)| ≤ 16 / (n : ℝ)^2 := by
  dsimp only
  let d := (n : ℝ) - i
  let z := fun r : ℕ => (r : ℝ) / (n * d)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hi' : (4 : ℝ)*i ≤ n := by exact_mod_cast hi
  have hd : (0 : ℝ) < d := by dsimp [d]; linarith
  have hden : (0 : ℝ) < n * d := mul_pos hn0 hd
  have hbound (r : ℕ) (hr : r ∈ range n) : z r ≤ 2 / n := by
    have hr' : (r : ℝ) < n := by exact_mod_cast mem_range.mp hr
    apply (div_le_div_iff₀ hden hn0).mpr
    nlinarith only [mul_nonneg hn0.le (show 0 ≤ 2*d-r by dsimp [d]; linarith)]
  have hhalf : (2 : ℝ) / n ≤ 1 / 2 := (div_le_iff₀ hn0).mpr (by linarith)
  have hz0 (r : ℕ) : 0 ≤ z r := div_nonneg (Nat.cast_nonneg _) hden.le
  have hsum1 : (∑ r ∈ range n, z r) = n * ((n : ℝ) - 1) / (2 * (n * d)) := by
    simp only [z, ← sum_div, (sumas_potencias n).1, div_div]
  have hsum2 : (∑ r ∈ range n, z r ^ 2 / 2) =
      n * ((n : ℝ)-1)*(2*n-1)/(12*(n*d)^2) := by
    simp only [z, div_pow, ← sum_div, (sumas_potencias n).2]
    ring_nf
  calc
    _ = |∑ r ∈ range n, (Real.log (1 - z r) + z r + z r ^ 2 / 2)| := by
      simp only [sum_add_distrib, hsum1, hsum2, z, d]
    _ ≤ ∑ r ∈ range n, |Real.log (1 - z r) + z r + z r ^ 2 / 2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ range n, 2 * (2 / (n : ℝ)) ^ 3 := by
      apply sum_le_sum
      intro r hr
      exact (log_resto_cubico (hz0 r) ((hbound r hr).trans hhalf)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz0 r) (hbound r hr) 3) (by norm_num))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; field_simp; ring

private theorem resto_racional (N I : ℝ) (hN : 4 ≤ N) (hI : 0 ≤ I) (hIN : 4 * I ≤ N) :
    let d := N - I
    |-(N * (N - 1) / (2 * (N * d))) - N * (N - 1) * (2*N - 1)/(12*(N*d)^2) +
      N / (2*d) - 1/2 + (N-1)/2 * (1/N + (1/N)^2/2) - (1/(12*N) + I/(6*N^2))| ≤
        2 / N ^ 2 + I ^ 2 / N ^ 3 := by
  let t := 1 / N
  let x := I / N
  let q := N / (N-I)
  have hn : 0 < N := by linarith
  have hd : 0 < N-I := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := (div_le_one hn).mpr (by linarith)
  have hx : 0 ≤ x := div_nonneg hI hn.le
  have hx' : x ≤ 1 := (div_le_one hn).mpr (by linarith)
  have hq : 0 ≤ q := div_nonneg hn.le hd.le
  have hq' : q ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  have hq2 : q ^ 2 ≤ 4 := by nlinarith [mul_nonneg hq (show 0 ≤ 2-q by linarith)]
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-x by linarith)]
  have hA : |(3-t)*q^2/12-1/4| ≤ 2 := by
    have htop : (3-t)*q^2 ≤ 3*4 := mul_le_mul (by linarith) hq2 (sq_nonneg q) (by norm_num)
    have hbot : 0 ≤ (3-t)*q^2 := mul_nonneg (by linarith) (sq_nonneg q)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hX : t * x ^ 3 * q ^ 2 / 6 ≤ t * x ^ 2 := by
    have htop := mul_le_mul (mul_le_mul_of_nonneg_left hx3 ht) hq2 (sq_nonneg q)
      (mul_nonneg ht (sq_nonneg x))
    nlinarith only [htop, mul_nonneg ht (sq_nonneg x)]
  dsimp only
  calc
    _ = |t^2 * ((3-t)*q^2/12-1/4) + -(t*x^3*q^2/6)| := by
      congr 1
      dsimp [t, x, q]
      field_simp
      ring
    _ ≤ |t^2 * ((3-t)*q^2/12-1/4)| + |-(t*x^3*q^2/6)| := abs_add_le _ _
    _ ≤ t^2 * 2 + t*x^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t), abs_neg,
        abs_of_nonneg (show 0 ≤ t*x^3*q^2/6 by positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg t)) hX
    _ = _ := by dsimp [t,x]; ring

private theorem resto_terminoHM (n i : ℕ) (hn : 4 ≤ n) (hi : 4*i ≤ n) :
    |terminoHM n i - (1/(12*(n : ℝ)) + i/(6*(n : ℝ)^2))| ≤
      19 / (n : ℝ)^2 + (i : ℝ)^2/(n : ℝ)^3 := by
  let N := (n : ℝ)
  let I := (i : ℝ)
  let d := N-I
  let P := N*(N-1)/(2*(N*d))
  let Q := N*(N-1)*(2*N-1)/(12*(N*d)^2)
  let B := (∑ r ∈ range n, Real.log (1-(r : ℝ)/(N*d))) + P + Q
  let E := Real.log (1-1/N) + 1/N + (1/N)^2/2
  let T := -P-Q+N/(2*d)-1/2+(N-1)/2*(1/N+(1/N)^2/2)-(1/(12*N)+I/(6*N^2))
  have hN : 4 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0 < N := by linarith
  have hb : |B| ≤ 16/N^2 := resto_bloque n i hn hi
  have ht : |T| ≤ 2/N^2 + I^2/N^3 := resto_racional N I hN (Nat.cast_nonneg _) (by dsimp [I,N]; exact_mod_cast hi)
  have he : |E| ≤ 2*(1/N)^3 := log_resto_cubico (by positivity) ((div_le_iff₀ hn0).mpr (by linarith))
  have hf : |(N-1)/2 * E| ≤ 1/N^2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (N-1)/2)]
    calc
      _ ≤ (N/2) * (2*(1/N)^3) := mul_le_mul (by linarith) he (abs_nonneg E) (by positivity)
      _ = _ := by field_simp
  calc
    _ = |B + -((N-1)/2 * E) + T| := by
      congr 1
      dsimp [B, E, T, P, Q, d, N, I, terminoHM]
      ring
    _ ≤ (|B| + |(N-1)/2 * E|) + |T| := by
      calc
        _ ≤ |B + -((N-1)/2 * E)| + |T| := abs_add_le _ _
        _ ≤ _ := add_le_add (by simpa only [abs_neg] using abs_add_le B (-((N-1)/2 * E))) le_rfl
    _ ≤ (16/N^2 + 1/N^2) + (2/N^2 + I^2/N^3) := add_le_add (add_le_add hb hf) ht
    _ = _ := by change _ = 19/N^2 + I^2/N^3; ring

/-- Lema 10.1(c) con constante absoluta 20 en todo el rango indicado, desde n = 4. -/
theorem comparacionHM_sublineal (n k : ℕ) (hn : 4 ≤ n) (hk : 4*k ≤ n) :
    |Real.log (Atilde k n / Rprima k n) - (k / (12 * (n : ℝ)) + (k : ℝ)^2 / (12*(n : ℝ)^2))| ≤
      20 * (k / (n : ℝ)^2 + (k : ℝ)^3 / (n : ℝ)^3) := by
  let N := (n : ℝ)
  let K := (k : ℝ)
  let A := fun i : ℕ => 1/(12*N) + i/(6*N^2)
  have hn0 : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hsum : (∑ i ∈ range k, A i) = K/(12*N) + K^2/(12*N^2) - K/(12*N^2) := by
    simp only [A, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, (sumas_potencias k).1]
    dsimp [K]
    ring
  have heach (i : ℕ) (hi : i ∈ range k) : |terminoHM n i - A i| ≤ 19/N^2 + K^2/N^3 := by
    have hil := mem_range.mp hi
    have h := resto_terminoHM n i hn (by omega)
    apply h.trans
    have hle : (i : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hil.le
    gcongr
  have hrest : |∑ i ∈ range k, (terminoHM n i - A i)| ≤ 19 * K/N^2 + K^3/N^3 := by
    calc
      _ ≤ ∑ i ∈ range k, |terminoHM n i - A i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range k, (19/N^2 + K^2/N^3) := sum_le_sum heach
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; dsimp [K]; ring
  rw [normalizacion_por_terminos n k (by omega) (by omega)]
  calc
    _ = |(∑ i ∈ range k, (terminoHM n i - A i)) + -(K/(12*N^2))| := by
      rw [sum_sub_distrib, hsum]
      dsimp [K, N]
      congr 1
      ring
    _ ≤ |∑ i ∈ range k, (terminoHM n i - A i)| + |-(K/(12*N^2))| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ K/(12*N^2))]
      change _ ≤ 20 * (K/N^2 + K^3/N^3)
      have hk2 : 0 ≤ K/N^2 := by positivity
      have hk3 : 0 ≤ K^3/N^3 := by positivity
      rw [show K/(12*N^2) = (K/N^2)/12 by ring]
      rw [show 19*K/N^2 = 19*(K/N^2) by ring] at hrest
      generalize K/N^2 = u at hk2 hrest ⊢
      generalize K^3/N^3 = v at hk3 hrest ⊢
      linarith only [hrest, hk2, hk3]

/-- Corolario 1.3(b) deducido del Teorema 1.2 y del lema 10.1(c). -/
theorem corolarioHM_b_de_teoremaS (hS : TeoremaS) : CorolarioHM_b := by
  obtain ⟨nS, CS, h⟩ := hS
  refine ⟨max nS 4, CS+21, ?_⟩
  intro n k hn hk hkn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hs := (h n k ((le_max_left _ _).trans hn) hk hkn).2
  have hc := comparacionHM_sublineal n k hn4 hkn
  have hA := (Atilde_pos k n (by omega) (by omega)).ne'
  have hR := (Rprima_pos k n (by omega) (by omega)).ne'
  have hL : (L k n : ℝ) ≠ 0 := by exact_mod_cast (L_pos k n (by omega)).ne'
  have hratio : Real.log ((L k n : ℝ) / Rprima k n) =
      Real.log ((L k n : ℝ) / Atilde k n) + Real.log (Atilde k n / Rprima k n) := by
    rw [Real.log_div hL hR, Real.log_div hL hA, Real.log_div hA hR]
    ring
  let N := (n : ℝ)
  let K := (k : ℝ)
  let E := Real.log ((L k n : ℝ) / Atilde k n) + K*(K-1)/(12*N^2)
  let D := Real.log (Atilde k n / Rprima k n) - (K/(12*N)+K^2/(12*N^2))
  calc
    _ = |E + D + K/(12*N^2)| := by rw [hratio]; dsimp [E,D,K,N]; congr 1; ring
    _ ≤ |E| + |D| + |K/(12*N^2)| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_of_nonneg (by dsimp [K,N]; positivity : 0 ≤ K/(12*N^2))]
      change |E| + |D| + K/(12*N^2) ≤ (CS+21)*(K/N^2+K^3/N^3)
      change |E| ≤ CS * (K/N^2 + K^3/N^3) at hs
      change |D| ≤ 20 * (K/N^2 + K^3/N^3) at hc
      have hk2 : 0 ≤ K/N^2 := by dsimp [K,N]; positivity
      have hk3 : 0 ≤ K^3/N^3 := by dsimp [K,N]; positivity
      rw [show K/(12*N^2) = (K/N^2)/12 by ring]
      generalize K/N^2 = u at hk2 hs hc ⊢
      generalize K^3/N^3 = v at hk3 hs hc ⊢
      linarith only [hs, hc, hk2, hk3]

end Erdos725.Articulo1
