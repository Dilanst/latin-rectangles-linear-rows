import Erdos725Articulo1.GammaTaylor

open Finset MeasureTheory Set

namespace Erdos725.Articulo1

/-- Densidad de T en el semieje positivo. -/
noncomputable def densidadGamma (K : ℕ) (t : ℝ) : ℝ := Real.exp (-t)*t^K/K.factorial

def IntegrableGamma (K : ℕ) (f : ℝ → ℝ) : Prop := IntegrableOn (fun t => f t*densidadGamma K t) (Ioi 0)

/-- Polinomio centrado escrito en potencias de K/T−1. -/
noncomputable def polGamma (K : ℕ) (j : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ l ∈ range (j+1), a l * ((K : ℝ)/t-1)^l

private theorem integrable_polGamma {K j : ℕ} (hj : j ≤ K) (a : ℕ → ℝ) :
    IntegrableGamma K (polGamma K j a) := by
  unfold IntegrableGamma polGamma densidadGamma
  simp only [sum_mul,mul_assoc]
  exact integrable_finset_sum _ (fun l hl => (integrable_gamma_centrada (K:=K) (j:=l)
    (by have := mem_range.mp hl; omega)).const_mul _)

private theorem media_polGamma {K j : ℕ} (hj : j ≤ K) (a : ℕ → ℝ) :
    mediaGamma K (polGamma K j a) = ∑ l ∈ range (j+1), a l * mediaGamma K (fun t => ((K : ℝ)/t-1)^l) :=
  mediaGamma_polinomio_centrado _ a (fun l hl => by have := mem_range.mp hl; omega)

private theorem media_constante_uno (K : ℕ) : mediaGamma K (fun _ => 1) = 1 := by
  simpa [Nat.factorial_ne_zero] using momento_gamma K 0 (Nat.zero_le _)

private theorem media_resta_dominada (K : ℕ) (f g r q : ℝ → ℝ)
    (hf : IntegrableGamma K f) (hg : IntegrableGamma K g) (hr : IntegrableGamma K r)
    (hq : IntegrableGamma K q) (h : ∀ t, 0<t → |f t-g t| ≤ r t+q t) :
    |mediaGamma K f-mediaGamma K g| ≤ mediaGamma K r + mediaGamma K q := by
  let d := densidadGamma K
  change |(∫ t in Ioi 0, f t*d t)-(∫ t in Ioi 0, g t*d t)| ≤ (∫ t in Ioi 0, r t*d t) + ∫ t in Ioi 0, q t*d t
  rw [← integral_sub hf hg, ← integral_add hr hq]
  apply (abs_integral_le_integral_abs).trans
  apply setIntegral_mono_on ((hf.sub hg).abs) (hr.add hq) measurableSet_Ioi
  intro t ht
  change |f t*d t-g t*d t| ≤ r t*d t+q t*d t
  have hd : 0 ≤ d t := by dsimp [d,densidadGamma]; have := (show 0<t from ht); positivity
  rw [← sub_mul,abs_mul,abs_of_nonneg hd,← add_mul]
  exact mul_le_mul_of_nonneg_right (h t ht) hd

private theorem fuera_polGamma {K : ℕ} {a : ℕ → ℝ} {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (ha : ∀ l ≤ 3, |a l| ≤ A) (t : ℝ) (ht : δ < |(K : ℝ)/t-1|) :
    |polGamma K 3 a t| ≤ 4*A*(1+1/δ)^4 * ((K : ℝ)/t-1)^4 := by
  let u := (K : ℝ)/t-1
  have hv : 1 ≤ 1+|u| := by linarith [abs_nonneg u]
  have hdiv : 1 ≤ |u|/δ := (one_le_div hδ).mpr ht.le
  have hh : 1+|u| ≤ (1+1/δ)*|u| := by rw [add_mul,one_mul,show 1/δ*|u|=|u|/δ by ring]; linarith only [hdiv]
  calc
    _ ≤ ∑ l ∈ range 4, |a l*u^l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range 4, A*(1+|u|)^4 := by
      apply sum_le_sum
      intro l hl
      rw [abs_mul,abs_pow]
      have hl' : l ≤ 3 := by have := mem_range.mp hl; omega
      have hp : |u| ^ l ≤ (1+|u|)^4 := (pow_le_pow_left₀ (abs_nonneg u) (by linarith) l).trans
        (pow_le_pow_right₀ hv (by omega))
      exact mul_le_mul (ha l hl') hp (by positivity) hA
    _ ≤ 4*(A*((1+1/δ)*|u|)^4) := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hh 4) hA) (by norm_num)
    _ = _ := by rw [mul_pow,Even.pow_abs (by decide : Even 4)]; dsimp [u]; ring

/-- Media de Taylor en la ventana y control integral exterior, en la escala de (F4).
`a 0 = 1 + f/K`, mientras que `a 2` es el coeficiente h″(1)/(2h(1)). -/
theorem media_taylor_gamma (K : ℕ) (hK : 8 ≤ K) (F : ℝ → ℝ) (a : ℕ → ℝ)
    (f A B δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hF : IntegrableGamma K F)
    (ha : ∀ l ≤ 3, |a l| ≤ A) (ha0 : a 0 = 1+f/K)
    (hdentro : ∀ t : ℝ, 0<t → |(K : ℝ)/t-1| ≤ δ →
      |F t-polGamma K 3 a t| ≤ A*(((K : ℝ)/t-1)^4 + ((K : ℝ)/t-1)^2/K + 1/(K : ℝ)^2))
    (hfuera : mediaGamma K (fun t => if δ < |(K : ℝ)/t-1| then |F t| else 0) ≤ B/(K : ℝ)^2) :
    |mediaGamma K F - (1+(f+a 2)/K)| ≤
      (B + 69*A + 64*(A+4*A*(1+1/δ)^4))/(K : ℝ)^2 := by
  let N := (K : ℝ)
  let u := fun t : ℝ => N/t-1
  let M := A+4*A*(1+1/δ)^4
  let q : ℕ → ℝ := fun l => if l=0 then A/N^2 else if l=2 then A/N else if l=4 then M else 0
  let R := fun t : ℝ => if δ < |u t| then |F t| else 0
  have hN : 8 ≤ N := by dsimp [N]; exact_mod_cast hK
  have hn : 0 < N := by linarith
  have hn1 : 0 < N-1 := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hAM : A ≤ M := le_add_of_nonneg_right (by positivity)
  have hq (t : ℝ) : polGamma K 4 q t = A/N^2 + (A/N)*(u t)^2 + M*(u t)^4 := by
    norm_num [polGamma,q,sum_range_succ,u,N]
  have hP (t : ℝ) (ht : 0<t) : |F t-polGamma K 3 a t| ≤ R t+polGamma K 4 q t := by
    rw [hq]
    by_cases hw : δ < |u t|
    · have hpoly := fuera_polGamma hA hδ ha t hw
      change |polGamma K 3 a t| ≤ 4*A*(1+1/δ)^4*(u t)^4 at hpoly
      have hh := abs_sub (F t) (polGamma K 3 a t)
      simp only [R, if_pos hw]
      dsimp [M]
      nlinarith only [hpoly, hh, show 0≤A/N^2 by positivity, show 0≤A/N*(u t)^2 by positivity,
        show 0≤A*(u t)^4 by positivity]
    · have hh := hdentro t ht (le_of_not_gt hw)
      change |F t-polGamma K 3 a t| ≤ A*((u t)^4+(u t)^2/N+1/N^2) at hh
      simp only [R, if_neg hw, zero_add]
      have hterm := mul_le_mul_of_nonneg_right hAM (show 0≤(u t)^4 by positivity)
      calc
        _ ≤ _ := hh
        _ = A/N^2+(A/N)*(u t)^2+A*(u t)^4 := by ring
        _ ≤ _ := add_le_add le_rfl hterm
  have hR : IntegrableGamma K R := by
    let S := {t : ℝ | δ < |u t|}
    have hs : MeasurableSet S := by dsimp [S,u]; measurability
    have hh : IntegrableOn (fun t => (S.indicator (fun t => |F t*densidadGamma K t|)) t) (Ioi 0) :=
      hF.abs.indicator hs
    apply IntegrableOn.congr_fun hh _ measurableSet_Ioi
    intro t ht
    have hd : 0 ≤ densidadGamma K t := by dsimp [densidadGamma]; have := (show 0<t from ht); positivity
    by_cases hw : δ < |u t| <;> simp [S,R,Set.indicator,hw,abs_mul,abs_of_nonneg hd]
  have herr := media_resta_dominada K F (polGamma K 3 a) R (polGamma K 4 q) hF
    (integrable_polGamma (by omega) a) hR (integrable_polGamma (by omega) q) hP
  obtain ⟨h1,h2,h3,h4⟩ := momentos_gamma_centrados K (by omega)
  let m3 := mediaGamma K (fun t => (u t)^3)
  let m4 := mediaGamma K (fun t => (u t)^4)
  have h34 : |m3|+m4 ≤ 64/N^2 := cota_momentos_superiores_gamma K hK
  have hm4 : 0 ≤ m4 := by
    dsimp [m4,u,N]
    rw [h4]
    have hNK : (8 : ℝ) ≤ K := by exact_mod_cast hK
    have hK1 : 0 < (K : ℝ)-1 := by linarith
    have hK2 : 0 < (K : ℝ)-2 := by linarith
    have hK3 : 0 < (K : ℝ)-3 := by linarith
    positivity
  have hm3le : |m3| ≤ 64/N^2 := by linarith
  have hm4le : m4 ≤ 64/N^2 := by linarith [abs_nonneg m3]
  have hvar : 1/(N-1) ≤ 2/N := (div_le_div_iff₀ hn1 hn).mpr (by linarith)
  have hqmean : mediaGamma K (polGamma K 4 q) = A/N^2 + A/N*(1/(N-1)) + M*m4 := by
    rw [media_polGamma (by omega)]
    norm_num [sum_range_succ, q, media_constante_uno, h1, h2, m4,u,N]
  have hE : |mediaGamma K F-mediaGamma K (polGamma K 3 a)| ≤
      (B+3*A+64*M)/N^2 := by
    rw [hqmean] at herr
    have htop := (mul_le_mul_of_nonneg_left hvar (show 0≤A/N by positivity))
    have h4top := mul_le_mul_of_nonneg_left hm4le hM
    calc
      _ ≤ _ := herr
      _ ≤ B/N^2 + (A/N^2+(A/N)*(2/N)+M*(64/N^2)) :=
        add_le_add hfuera (add_le_add (add_le_add le_rfl htop) h4top)
      _ = _ := by ring
  have hPM : mediaGamma K (polGamma K 3 a) = 1+f/N + a 2/(N-1) + a 3*m3 := by
    rw [media_polGamma (by omega)]
    norm_num [sum_range_succ, media_constante_uno, h1, h2, ha0, m3,u,N]
    ring
  have hcoeff : |mediaGamma K (polGamma K 3 a)-(1+(f+a 2)/N)| ≤ 66*A/N^2 := by
    have hid : mediaGamma K (polGamma K 3 a)-(1+(f+a 2)/N) = a 2/(N*(N-1))+a 3*m3 := by
      rw [hPM]; field_simp; ring
    rw [hid]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos (mul_pos hn hn1),abs_mul]
    calc
      _ ≤ A/(N*(N-1))+A*(64/N^2) := add_le_add
        (div_le_div_of_nonneg_right (ha 2 (by decide)) (mul_pos hn hn1).le)
        (mul_le_mul (ha 3 (by decide)) hm3le (abs_nonneg m3) hA)
      _ ≤ A/(N*(N/2))+A*(64/N^2) := by gcongr; linarith
      _ = _ := by field_simp; ring
  exact (abs_sub_le _ (mediaGamma K (polGamma K 3 a)) _).trans ((add_le_add hE hcoeff).trans_eq (by dsimp [M,N]; ring))

end Erdos725.Articulo1
