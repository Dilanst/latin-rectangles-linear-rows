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

private theorem resto_bloque_lineal (n i : ℕ) (hn : 2 ≤ n) (hi : i+2 ≤ n) (M : ℝ)
    (hM : 1 ≤ M) (hcond : (n : ℝ) ≤ M * ((n : ℝ) - i)) :
    let d := (n : ℝ) - i
    |(∑ r ∈ range n, Real.log (1 - (r : ℝ) / (n * d))) + n * ((n : ℝ)-1)/(2*(n*d)) +
      n * ((n : ℝ)-1) * (2*n-1)/(12*(n*d)^2)| ≤ 2 * M^3 / (n : ℝ)^2 := by
  dsimp only
  let d := (n : ℝ) - i
  let z := fun r : ℕ => (r : ℝ) / (n*d)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdi : (i : ℝ)+2 ≤ n := by exact_mod_cast hi
  have hd : 0 < d := by dsimp [d]; linarith
  have hden := mul_pos hn0 hd
  have hz0 (r : ℕ) : 0 ≤ z r := div_nonneg (Nat.cast_nonneg _) hden.le
  have hbound (r : ℕ) (hr : r ∈ range n) : z r ≤ M / n ∧ z r ≤ 1/2 := by
    have hr' : (r : ℝ) < n := by exact_mod_cast mem_range.mp hr
    constructor
    · apply (div_le_div_iff₀ hden hn0).mpr
      nlinarith only [mul_nonneg hn0.le (show 0 ≤ M*d-r by dsimp [d]; linarith)]
    · apply (div_le_iff₀ hden).mpr
      nlinarith only [mul_nonneg hn0.le (show 0 ≤ d-2 by dsimp [d]; linarith), hr']
  have hsum1 : (∑ r ∈ range n, z r) = n * ((n : ℝ)-1)/(2*(n*d)) := by
    simp only [z, ← sum_div, (sumas_potencias n).1, div_div]
  have hsum2 : (∑ r ∈ range n, z r^2/2) = n*((n : ℝ)-1)*(2*n-1)/(12*(n*d)^2) := by
    simp only [z, div_pow, ← sum_div, (sumas_potencias n).2]
    ring_nf
  calc
    _ = |∑ r ∈ range n, (Real.log (1-z r) + z r + z r^2/2)| := by
      simp only [sum_add_distrib, hsum1, hsum2, z, d]
    _ ≤ ∑ r ∈ range n, |Real.log (1-z r) + z r + z r^2/2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ range n, 2*(M/(n : ℝ))^3 := by
      apply sum_le_sum
      intro r hr
      exact (log_resto_cubico (hz0 r) (hbound r hr).2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz0 r) (hbound r hr).1 3) (by norm_num))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; field_simp

private theorem termino_lineal (n i : ℕ) (hn : 2 ≤ n) (hi : i+2 ≤ n) (M : ℝ) (hM : 1 ≤ M)
    (hcond : (n : ℝ) ≤ M * ((n : ℝ) - i)) :
    |terminoHM n i - alpha ((i : ℝ)/n) / n| ≤ (2*M^3+M^2+2)/(n : ℝ)^2 := by
  let N := (n : ℝ)
  let I := (i : ℝ)
  let d := N-I
  let q := N/d
  let t := 1/N
  let P := N*(N-1)/(2*(N*d))
  let Q := N*(N-1)*(2*N-1)/(12*(N*d)^2)
  let B := (∑ r ∈ range n, Real.log (1 - (r : ℝ)/(N*d))) + P + Q
  let E := Real.log (1-t) + t + t^2/2
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0 < N := by linarith
  have hI : (i : ℝ)+2 ≤ n := by exact_mod_cast hi
  have hd : 0 < d := by dsimp [d,N,I]; linarith
  have hq : 0 ≤ q := div_nonneg hn0.le hd.le
  have hq' : q ≤ M := (div_le_iff₀ hd).mpr hcond
  have hq2 := pow_le_pow_left₀ hq hq' 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1/2 := (div_le_iff₀ hn0).mpr (by linarith)
  have hb : |B| ≤ 2*M^3/N^2 := resto_bloque_lineal n i hn hi M hM hcond
  have he : |E| ≤ 2*t^3 := log_resto_cubico ht ht'
  have hf : |(N-1)/2 * E| ≤ 1/N^2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (N-1)/2)]
    calc
      _ ≤ (N/2) * (2*t^3) := mul_le_mul (by linarith) he (abs_nonneg E) (by positivity)
      _ = _ := by dsimp [t]; field_simp
  have hu : |(3-t)*q^2/12-1/4| ≤ M^2+1 := by
    have htop : (3-t)*q^2 ≤ 3*M^2 := mul_le_mul (by linarith) hq2 (sq_nonneg q) (by norm_num)
    have hbot : 0 ≤ (3-t)*q^2 := mul_nonneg (by linarith) (sq_nonneg q)
    exact abs_le.mpr ⟨by linarith [sq_nonneg M], by linarith [sq_nonneg M]⟩
  have hT := mul_le_mul_of_nonneg_left hu (sq_nonneg t)
  calc
    _ = |B + -((N-1)/2 * E) + t^2 * ((3-t)*q^2/12-1/4)| := by
      congr 1
      change _ = (∑ r ∈ range n, Real.log (1 - (r : ℝ)/(N*d))) + P + Q +
        -((N-1)/2*E) + t^2*((3-t)*q^2/12-1/4)
      change (∑ r ∈ range n, Real.log (1 - (r : ℝ)/(N*d))) + N/(2*d)-1/2-
        (N-1)/2*Real.log (1-t) - alpha (I/N)/N = _
      have hsub : 1-I/N = d/N := by dsimp [d]; field_simp
      unfold alpha
      rw [hsub]
      dsimp only [E,P,Q,t,q]
      field_simp
      ring
    _ ≤ (|B| + |(N-1)/2*E|) + |t^2*((3-t)*q^2/12-1/4)| := by
      apply (abs_add_le _ _).trans
      exact add_le_add (by simpa only [abs_neg] using abs_add_le B (-((N-1)/2*E))) le_rfl
    _ ≤ (2*M^3/N^2 + 1/N^2) + t^2*(M^2+1) := by
      rw [abs_mul (t^2), abs_of_nonneg (sq_nonneg t)]
      exact add_le_add (add_le_add hb hf) hT
    _ = _ := by dsimp [t,N]; ring

/-- Lema 10.1(b). La estimación vale desde n = 2 para todo c < 1 fijo. -/
theorem comparacionHM_lineal (c : ℝ) (hc : c < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ,
    2 ≤ n → (k : ℝ) ≤ c*n →
    |Real.log (Atilde k n / Rprima k n) - (∑ i ∈ range k, alpha ((i : ℝ)/n)) / n| ≤
      C*k/(n : ℝ)^2 := by
  let M := max 1 (1/(1-c))
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hc0 : 0 < 1-c := by linarith
  have hMc : 1 ≤ M*(1-c) := (div_le_iff₀ hc0).mp (le_max_right _ _)
  refine ⟨2*M^3+M^2+2, by positivity, ?_⟩
  intro n k hn hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn : k < n := by exact_mod_cast (hk.trans_lt (by nlinarith only [mul_pos hc0 hn0] : c*n < (n : ℝ)))
  rw [normalizacion_por_terminos n k hn hkn.le, sum_div, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range k, |terminoHM n i - alpha ((i : ℝ)/n)/n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, (2*M^3+M^2+2)/(n : ℝ)^2 := by
      apply sum_le_sum
      intro i hi
      have hik := mem_range.mp hi
      apply termino_lineal n i hn (by omega) M hM
      have hir : (i : ℝ) ≤ k := by exact_mod_cast hik.le
      have hd : (1-c)*n ≤ (n : ℝ)-i := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hd hM0, mul_le_mul_of_nonneg_right hMc hn0.le]
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- Corolario 1.3(a) a partir del Teorema 1.1 y de las dos identidades para α. -/
theorem corolarioHM_a_de_teoremaA (hA : TeoremaA) : CorolarioHM_a := by
  intro c hc hc1
  obtain ⟨nA, CA, h⟩ := hA c hc hc1
  obtain ⟨CB, hCB, hB⟩ := comparacionHM_lineal c hc1
  refine ⟨max nA 2, CA+CB, ?_⟩
  intro n k hn hk hkc
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hkn : k < n := by exact_mod_cast (hkc.trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc1) hn0] : c*n < (n : ℝ)))
  have h1 := (h n k ((le_max_left _ _).trans hn) hk hkc).1
  have h2 := hB n k hn2 hkc
  have hs : (∑ i ∈ range k, psi ((i : ℝ)/n)) + (∑ i ∈ range k, alpha ((i : ℝ)/n)) = (k : ℝ)/12 := by
    rw [← sum_add_distrib]
    have hterm (i : ℕ) (hi : i ∈ range k) : psi ((i : ℝ)/n) + alpha ((i : ℝ)/n) = 1/12 := by
      rw [add_comm]
      exact alpha_add_psi ((div_lt_one hn0).mpr (by exact_mod_cast (mem_range.mp hi).trans hkn))
    rw [sum_congr rfl hterm]
    simp [div_eq_mul_inv]
  have hlog : Real.log ((L k n : ℝ) / Rprima k n) = Real.log ((L k n : ℝ) / Atilde k n) +
      Real.log (Atilde k n / Rprima k n) := by
    have hL : (L k n : ℝ) ≠ 0 := by exact_mod_cast (L_pos k n hkn.le).ne'
    have hP := (Rprima_pos k n hkn.le hn2).ne'
    have hAt := (Atilde_pos k n hkn.le hn2).ne'
    rw [Real.log_div hL hP, Real.log_div hL hAt, Real.log_div hAt hP]
    ring
  have hr : (n : ℝ)^((3:ℝ)/2) ≤ (n : ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h2' := h2.trans (div_le_div_of_nonneg_left (mul_nonneg hCB (Nat.cast_nonneg _))
    (Real.rpow_pos_of_pos hn0 _) hr)
  calc
    _ = |(Real.log ((L k n : ℝ) / Atilde k n) - (∑ i ∈ range k, psi ((i : ℝ)/n))/n) +
        (Real.log (Atilde k n / Rprima k n) - (∑ i ∈ range k, alpha ((i : ℝ)/n))/n)| := by
      rw [hlog]
      congr 1
      linear_combination (norm := ring_nf) hs / (n : ℝ)
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add h1 h2').trans_eq (by ring))

private theorem Rprima_cero (n : ℕ) : Rprima 0 n = 1 := by
  have hf : (0 : ℝ) < (n*n).factorial := by exact_mod_cast Nat.factorial_pos _
  simp [Rprima, pow_two, hf.ne']

open Filter Topology

/-- El límite de 1.3 para cualquier sucesión k(n)/n → x en [0,1), incluidos términos con k(n)=0. -/
theorem corolarioHM_limite_de_a (hA : CorolarioHM_a) : CorolarioHM_limite := by
  intro k x hx0 hx1 hx
  let c := (x+1)/2
  have hxc : x < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  obtain ⟨nA,C,h⟩ := hA c (hx0.trans_lt hxc) hc1
  have hratio : ∀ᶠ n : ℕ in atTop, (k n : ℝ)/n < c := hx.eventually (gt_mem_nhds hxc)
  let z := fun n : ℕ => (L (k n) n : ℝ) / Rprima (k n) n
  let e := fun n : ℕ => Real.log (z n) - ((k n : ℝ)/n)/12
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^(-(1/2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto e atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => C * ((k n : ℝ)/n) * (n : ℝ)^(-(1/2 : ℝ))) atTop (𝓝 0) := by
      simpa using (hx.const_mul C).mul hpow
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hratio, eventually_ge_atTop (max nA 2)] with n hnc hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hkn := (div_lt_iff₀ hn0).mp hnc
    by_cases hk : k n = 0
    · simp [e,z,hk,L_cero,Rprima_cero]
    · have hE := h n (k n) ((le_max_left _ _).trans hn) (by omega) hkn.le
      have hrpow : (n : ℝ) ^ ((3 : ℝ)/2) = (n : ℝ) * (n : ℝ)^(1/2 : ℝ) := by
        rw [show (3:ℝ)/2=1+1/2 by norm_num, Real.rpow_add hn0, Real.rpow_one]
      rw [hrpow] at hE
      rw [Real.rpow_neg hn0.le]
      change |Real.log (z n) - ((k n : ℝ)/n)/12| ≤ _
      convert hE using 1 <;> dsimp [z] <;> ring_nf
  have hlog : Tendsto (fun n => Real.log (z n)) atTop (𝓝 (x/12)) := by
    have hsum := he.add (hx.div_const 12)
    simpa [e] using hsum
  apply (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr'
  filter_upwards [hratio, eventually_ge_atTop 2] with n hnc hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkc := (div_lt_iff₀ hn0).mp hnc
  have hkn : k n ≤ n := by exact_mod_cast hkc.le.trans (by nlinarith only [mul_pos (sub_pos.mpr hc1) hn0] : c*n ≤ (n : ℝ))
  exact Real.exp_log (div_pos (by exact_mod_cast L_pos (k n) n hkn) (Rprima_pos _ _ hkn hn))

theorem corolarioHM_limite_de_teoremaA (hA : TeoremaA) : CorolarioHM_limite :=
  corolarioHM_limite_de_a (corolarioHM_a_de_teoremaA hA)

end Erdos725.Articulo1

