import Erdos725Articulo1.ErrorFilaLineal
import Erdos725Articulo1.UniformeCoef
import Erdos725Articulo1.CotasGlobales
import Erdos725Articulo1.SucesoBueno
import Erdos725Articulo1.ColaPolinomio
import Erdos725Articulo1.TrasladoVarianza

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

namespace FilaLineal

private theorem base_f0 {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) (hc : c < 1) :
    -f0 t ≤ 1/(1-c)^2 := by
  have ht1 : 0 < 1-t := by linarith
  have hc1 : 0 < 1-c := by linarith
  have hsq : (1-c)^2 ≤ (1-t)^2 := pow_le_pow_left₀ hc1.le (by linarith) 2
  have ht' : t*(1+t) ≤ 2 := by nlinarith [mul_nonneg ht ht1.le]
  unfold f0
  rw [neg_mul, neg_div, neg_neg]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg (1-c)), sq_nonneg (1-t)]

private theorem error_exterior {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hB : HipBregman)
    {c : ℝ} (hc : c < 1) (hmN : (m:ℝ) ≤ c*n) (hm : m<n) (hσ : EsLatino σ) :
    let M := 1/(1-c)
    let T := 1/(1-c)^2
    let e := (((Centrada σ)ᵀ*Centrada σ)^2).trace
    |Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n)-1-e/4| ≤
      (Real.exp (M+T)+1+M^3/4)*(n:ℝ)^(M/2) := by
  let M := 1/(1-c)
  let T := 1/(1-c)^2
  let e := (((Centrada σ)ᵀ*Centrada σ)^2).trace
  have hM : 0 < M := one_div_pos.mpr (sub_pos.mpr hc)
  have hT : 0 ≤ T := one_div_nonneg.mpr (sq_nonneg _)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hE : e ≤ M^3 := traza_cuadrada_cota_global hc hmN hm hσ
  have he : 0 ≤ e := (by positivity : 0 ≤ ‖Centrada σ‖^4).trans (norma_cuarta_le_traza _)
  have hf := base_f0 (by positivity : 0 ≤ (m:ℝ)/n) ((div_le_iff₀ hn0).mpr hmN) hc
  have hf' : -(f0 ((m:ℝ)/n)/n) ≤ T := by
    rw [← neg_div]
    exact (div_le_div_of_nonneg_right hf hn0.le).trans (div_le_self hT hn)
  have hp : Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n) ≤ Real.exp (M+T)*(n:ℝ)^(M/2) := by
    rw [Real.rpow_def_of_pos hn0,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [Yfila_le_bregman hB hc hmN hm hσ])
  have hpow : 1 ≤ (n:ℝ)^(M/2) := Real.one_le_rpow hn (by positivity)
  change _ ≤ (Real.exp (M+T)+1+M^3/4)*(n:ℝ)^(M/2)
  change |Real.exp _ -1-e/4| ≤ _
  have hadd := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1+M^3/4 by positivity)
  have hpp := mul_nonneg (Real.exp_pos (M+T)).le (zero_le_one.trans hpow)
  have hp0 := Real.exp_pos (Yfila σ-f0 ((m:ℝ)/n)/n)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem error_bueno {N W f f₀ r Y e g a b : ℝ} (hn : 0 < N) (he : 0 ≤ e)
    (hY : Y = W+f/N+r) (hr : |r| ≤ b/N^2) (hf : |f-f₀| ≤ a*e)
    (hW : |W-e/4| ≤ g*(e*Real.sqrt e)) :
    |Y-f₀/N-e/4| ≤ (1+|g|+|a|+|b|)*(e*Real.sqrt e + e/N + 1/N^2) := by
  let K := 1+|g|+|a|+|b|
  have ha : a ≤ K := by dsimp [K]; linarith [le_abs_self a,abs_nonneg b,abs_nonneg g]
  have hb : b ≤ K := by dsimp [K]; linarith [le_abs_self b,abs_nonneg a,abs_nonneg g]
  have hg : g ≤ K := by dsimp [K]; linarith [le_abs_self g,abs_nonneg a,abs_nonneg b]
  have hf' : |(f-f₀)/N| ≤ K*(e/N) := by
    rw [abs_div,abs_of_pos hn, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.trans (mul_le_mul_of_nonneg_right ha he)) hn.le
  have hr' : |r| ≤ K*(1/N^2) := by
    rw [← mul_div_assoc,mul_one]
    exact hr.trans (div_le_div_of_nonneg_right hb (sq_nonneg _))
  have hW' := hW.trans (mul_le_mul_of_nonneg_right hg (mul_nonneg he (Real.sqrt_nonneg _)))
  rw [hY,show W+f/N+r-f₀/N-e/4 = (W-e/4)+(f-f₀)/N+r by ring]
  calc
    _ ≤ |W-e/4| + |(f-f₀)/N| + |r| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ K*(e*Real.sqrt e) + K*(e/N) + K*(1/N^2) := add_le_add (add_le_add hW' hf') hr'
    _ = _ := by dsimp [K]; ring

/-- Las contribuciones buena y excepcional dejan el primer momento de ε [teorema_a.tex:10–34]. -/
theorem media_exp_centrada (hL : HipLestrella) (hB : HipBregman) {c : ℝ} (hc0 : 0 < c) (hc : c < 1) :
    ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, n0 ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
      |mediaLat m n (fun σ => Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n))-1-
        mediaLat m n (fun σ => (((Centrada σ)ᵀ*Centrada σ)^2).trace)/4| ≤
      C/((n:ℝ)*Real.sqrt n) := by
  let M := 1/(1-c)
  let s := (2:ℝ)^(-(4:ℝ)⁻¹)
  let g := c/(1-c)
  let A := CoefResidual.majC3 s g (g^2+2*g^3/(1-c))
  let J := Real.exp (M+1/(1-c)^2)+1+M^3/4
  let D := 2*c^4/(1-c)^4+18/(1-c)^8
  have hc1 : 0 < 1-c := sub_pos.mpr hc
  have hM : 1 ≤ M := (le_div_iff₀ hc1).mpr (by linarith)
  have hs : s < 1 := by dsimp [s]; linarith [brecha_codegrado_numerica]
  have hs0 : 0 < s := by positivity
  have ha : 0 < 2*(radioBueno c)^2 := by unfold radioBueno; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨nL,CE,hCE⟩ := factorizacion_fila hL hM (sub_pos.mpr hs) (by linarith : 1-s ≤ 1)
  let K := 1+|(1-s^2)⁻¹|+|A|+|CE|
  let K' := 3*Real.exp (1+3*K)*K+1
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg (1-s^2)⁻¹,abs_nonneg A,abs_nonneg CE]
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  obtain ⟨nT,hT⟩ := cola_polinomio_exponencial ha J (M/2+2)
  refine ⟨max 1 (max nL (max nT ⌈40/(1-c)^2⌉₊)), K'*(D+1)+1, by positivity, ?_⟩
  intro n m hsz hm hmN
  have hn : 1 ≤ n := (le_max_left ..).trans hsz
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hmn : m < n := by exact_mod_cast hmN.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos hc1 hn0])
  have hbN : 40/(1-c)^2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊ ≤ n by omega))
  let e (σ : Fin m → Equiv.Perm (Fin n)) := (((Centrada σ)ᵀ*Centrada σ)^2).trace
  let F (σ : Fin m → Equiv.Perm (Fin n)) := Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n)
  have hgood (σ : Fin m → Equiv.Perm (Fin n)) (hσ : σ ∈ Lat m n) (hb : EsBueno c σ) :
      |F σ-1-e σ/4| ≤ K'*(Real.sqrt n*(e σ)^2+1/((n:ℝ)*Real.sqrt n)) := by
    have hlat := (mem_filter.mp hσ).2
    obtain ⟨_,hρ,he1⟩ := clase_de_bueno hc hbN hmN hlat hb
    have hρ' : ‖Centrada σ‖ ≤ s := hρ
    have ht : 1/(1-(m:ℝ)/n) ≤ M := one_div_le_one_div_of_le hc1 (by
      linarith [(div_le_iff₀ hn0).mpr hmN])
    obtain ⟨r,hy,hr⟩ := hCE n m (by omega) hmn σ hlat ht (by linarith)
    have hcoef := CoefResidual.cota_coeficiente hlat hmn (hρ'.trans_lt hs)
    have hconst := CoefResidual.cota_uniforme_C3 hmn hc hmN hs hρ'
    have he : 0 ≤ e σ := (by positivity : 0 ≤ ‖Centrada σ‖^4).trans (norma_cuarta_le_traza _)
    have hf : |fe (Normalizada σ)-f0 ((m:ℝ)/n)| ≤ A*e σ :=
      hcoef.trans (mul_le_mul_of_nonneg_right hconst he)
    exact error_exp_fila_buena hn1 he he1 hK (error_bueno hn0 he hy hr hf (W_menos_cuarto hlat hmn hs hρ'))
  have hpow : 0 ≤ (n:ℝ)^(M/2) := by positivity
  have hbad (σ : Fin m → Equiv.Perm (Fin n)) (hσ : σ ∈ Lat m n) (_ : ¬EsBueno c σ) :
      |F σ-1-e σ/4| ≤ J*(n:ℝ)^(M/2) := error_exterior hB hc hmN hmn (mem_filter.mp hσ).2
  have hmedia := media_error hmn.le hK' (mul_nonneg hJ hpow) hgood hbad
    (segundo_epsilon_uniforme hm hmn c hc hmN) (prob_no_bueno hc hbN hm hmN) hn
  have hsmall : (J*(n:ℝ)^(M/2))*((n:ℝ)^2*Real.exp (-2*(radioBueno c)^2*n)) ≤ 1/(n:ℝ)^2 := by
    have hh := hT n (by omega)
    rw [Real.rpow_add hn0] at hh
    norm_num only [Real.rpow_two] at hh
    convert hh using 1
    ring_nf
  have hsN : Real.sqrt (n:ℝ) ≤ n := by
    nlinarith [Real.sq_sqrt hn0.le, mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr (Real.one_le_sqrt.mpr hn1))]
  have hcmp : 1/(n:ℝ)^2 ≤ 1/((n:ℝ)*Real.sqrt n) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hsN hn0.le
  change |mediaLat m n F-1-mediaLat m n e/4| ≤ _
  rw [add_div]
  exact hmedia.trans (add_le_add le_rfl (hsmall.trans hcmp))

end FilaLineal

/-- Proposición 8.1 con la conclusión sobre la media de ε de 7.1 [teorema_a.tex:2–7,34–38]. -/
theorem fila_lineal_de_media_traza (hL : HipLestrella) (hB : HipBregman) (hV : MediaTrazaLineal) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ nA : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n m : ℕ, nA ≤ n → (m:ℝ) ≤ c*n →
      |Real.log (mediaLat m n (fun σ => Real.exp (Yfila σ))) - psi ((m:ℝ)/n)/n| ≤
        C/(n:ℝ)^((3:ℝ)/2) := by
  intro c hc0 hc
  obtain ⟨nF,F,hF,hrow⟩ := FilaLineal.media_exp_centrada hL hB hc0 hc
  obtain ⟨nV,V,hV0,hmean⟩ := hV c hc0 hc
  let H := F+V/4
  let A := (c/(1-c))^2/2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := H+2*(H+A)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨max 1 (max nF (max nV ⌈2*H⌉₊)),C,hC,?_⟩
  intro n m hsz hmN
  have hn : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hmn : m < n := by exact_mod_cast hmN.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  by_cases hm0 : m = 0
  · subst m
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp [media_exp_Yfila hmn, L_uno, L_cero, factorD, f0, psi, gg, hf,
      div_nonneg hC (Real.rpow_nonneg hn0.le _)]
  have hm : 1 ≤ m := by omega
  let q := mediaLat m n (fun σ => Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n))
  let E := mediaLat m n (fun σ => (((Centrada σ)ᵀ*Centrada σ)^2).trace)
  let g := Razon m n
  let v := g^2/(2*n)
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hmn)
  have hg0 : 0 ≤ g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hg : g ≤ c/(1-c) := (div_le_div_iff₀ hd (sub_pos.mpr hc)).mpr (by linarith)
  have hv : v ≤ A/n := by
    dsimp [v,A]
    rw [div_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hg0 hg 2) (by positivity)
  have hr : |q-1-E/4| ≤ F/((n:ℝ)*Real.sqrt n) := hrow n m (by omega) hm hmN
  have ht : |E-2*g^2/n| ≤ V/((n:ℝ)*Real.sqrt n) := by
    simpa only [FilaLineal.potencia_tres_medios hn0.le] using hmean n m (by omega) hm hmN
  have he : |q-1-v| ≤ H/((n:ℝ)*Real.sqrt n) := by
    have heq : q-1-v = (q-1-E/4)+(E-2*g^2/n)/4 := by dsimp [v]; ring
    rw [heq]
    calc
      _ ≤ |q-1-E/4| + |(E-2*g^2/n)/4| := abs_add_le _ _
      _ ≤ F/((n:ℝ)*Real.sqrt n)+(V/((n:ℝ)*Real.sqrt n))/4 := by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
        exact add_le_add hr (div_le_div_of_nonneg_right ht (by norm_num))
      _ = _ := by dsimp [H]; ring
  have hs : 2*H ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2*H⌉₊ ≤ n by omega))
  have hlog := FilaLineal.log_primer_orden hn' hH hA hs hv0 hv he
  have hq : 0 < q := by
    apply div_pos (sum_pos (fun _ _ => Real.exp_pos _) (card_pos.mp (L_pos m n hmn.le)))
    exact_mod_cast L_pos m n hmn.le
  have hsplit : mediaLat m n (fun σ => Real.exp (Yfila σ)) = Real.exp (f0 ((m:ℝ)/n)/n)*q := by
    dsimp only [q]
    rw [← FilaLineal.media_multiplicar]
    apply congrArg (mediaLat m n)
    funext σ
    rw [← Real.exp_add, add_sub_cancel]
  have hratio : gg ((m:ℝ)/n) = g := by dsimp [gg,g,Razon]; field_simp
  rw [hsplit,Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp,psi,hratio,
    FilaLineal.potencia_tres_medios hn0.le]
  change |f0 ((m:ℝ)/n)/n+Real.log q-(f0 ((m:ℝ)/n)+g^2/2)/n| ≤ _
  convert hlog using 2
  dsimp [v]
  ring

end Erdos725.Articulo1
