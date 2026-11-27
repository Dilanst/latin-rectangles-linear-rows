import Erdos725Articulo1.Coeficiente

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem exp_lipschitz {x y k : ℝ} (hx : x ≤ k) (hy : y ≤ k) :
    |Real.exp x - Real.exp y| ≤ Real.exp k * |x-y| := by
  have paso (a b : ℝ) (hab : a ≤ b) (hb : b ≤ k) : Real.exp b - Real.exp a ≤ Real.exp k*(b-a) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
    rw [← Real.exp_add, add_sub_cancel] at h
    exact (by linarith : Real.exp b - Real.exp a ≤ Real.exp b*(b-a)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab))
  rcases le_total x y with hh | hh
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hh)), abs_of_nonpos (sub_nonpos.mpr hh)]
    simpa only [neg_sub] using paso x y hh hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hh)), abs_of_nonneg (sub_nonneg.mpr hh)]
    exact paso y x hh hx

private theorem escalas_error {s e : ℝ} (hs : 1 ≤ s) (he : 0 ≤ e) :
    e*Real.sqrt e ≤ s*e^2+1/s^3 ∧ e/s^2 ≤ s*e^2+1/s^3 ∧
    1/s^4 ≤ s*e^2+1/s^3 ∧ e^2 ≤ s*e^2+1/s^3 := by
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hi : 0 < 1/s := by positivity
  have hpow : 1/s^4 ≤ 1/s^3 := by
    apply one_div_le_one_div_of_le (pow_pos hs' _)
    exact pow_le_pow_right₀ hs (by norm_num)
  have hthird := hpow.trans (le_add_of_nonneg_left (by positivity : 0 ≤ s*e^2))
  have hfour : e^2 ≤ s*e^2+1/s^3 :=
    (le_mul_of_one_le_left (sq_nonneg _) hs).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨?_, ?_, hthird, hfour⟩
  · by_cases hh : Real.sqrt e ≤ 1/s
    · have he' : e ≤ (1/s)^2 := by simpa [Real.sq_sqrt he] using (sq_le_sq₀ (Real.sqrt_nonneg e) hi.le).mpr hh
      have ht := mul_le_mul he' hh (Real.sqrt_nonneg e) (sq_nonneg _)
      calc
        _ ≤ (1/s)^2*(1/s) := ht
        _ = 1/s^3 := by field_simp
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · have hh' : 1 ≤ s*Real.sqrt e := by
        have hi' := (div_le_iff₀ hs').mp (le_of_lt (lt_of_not_ge hh))
        linarith
      have hroot : Real.sqrt e ≤ s*e := by
        have hz := mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg e)
        rw [mul_assoc, ← sq, Real.sq_sqrt he] at hz
        simpa using hz
      have hz := mul_le_mul_of_nonneg_left hroot he
      nlinarith [show 0 ≤ 1/s^3 by positivity]
  · by_cases hh : e ≤ 1/s^2
    · have hz := div_le_div_of_nonneg_right hh (sq_nonneg s)
      calc
        _ ≤ (1/s^2)/s^2 := hz
        _ = 1/s^4 := by field_simp
        _ ≤ _ := hthird
    · have hz := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hh)) he
      calc
        _ = e*(1/s^2) := by ring
        _ ≤ e^2 := by simpa [pow_two e] using hz
        _ ≤ _ := hfour

/-- Error puntual de la exponencial en el suceso bueno, en una escala cuya media sólo exige
el segundo momento de ε [teorema_a.tex:10–28]. -/
theorem error_exp_fila_buena {N e η K : ℝ} (hN : 1 ≤ N) (he : 0 ≤ e) (he1 : e ≤ 1/2)
    (hK : 1 ≤ K) (herr : |η-e/4| ≤ K*(e*Real.sqrt e + e/N + 1/N^2)) :
    |Real.exp η - 1 - e/4| ≤ (3*Real.exp (1+3*K)*K+1)*
      (Real.sqrt N*e^2 + 1/(N*Real.sqrt N)) := by
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let s := Real.sqrt N
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hN
  have hs2 : s^2 = N := Real.sq_sqrt hN'.le
  have h0 : 0 ≤ K := zero_le_one.trans hK
  have hs3 : s^3 = N*s := by rw [pow_succ,hs2]
  have hs4 : s^4 = N^2 := by rw [← hs2]; ring
  obtain ⟨a,b,d,q⟩ := escalas_error hs he
  rw [hs3] at a b d q
  rw [hs2] at b
  rw [hs4] at d
  have hroot : Real.sqrt e ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h1 : e*Real.sqrt e ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hroot he]
  have h2 : e/N ≤ 1 := (div_le_one hN').mpr (by linarith)
  have h3 : 1/N^2 ≤ 1 := (div_le_one (sq_pos_of_pos hN')).mpr (one_le_pow₀ hN)
  have hη : η ≤ 1+3*K := by
    have hz := (abs_le.mp herr).2
    have hz' := mul_le_mul_of_nonneg_left (show e*Real.sqrt e + e/N + 1/N^2 ≤ 3 by linarith) h0
    linarith
  have ht := exp_lipschitz hη (by linarith : e/4 ≤ 1+3*K)
  have hTaylor := Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg (by positivity)]; linarith : |e/4| ≤ 1)
  have hsum : e*Real.sqrt e + e/N + 1/N^2 ≤ 3*(s*e^2+1/(N*s)) := by linarith
  have hq : (e/4)^2 ≤ s*e^2+1/(N*s) := (by nlinarith [sq_nonneg e] : (e/4)^2 ≤ e^2).trans q
  have htriangle := abs_add_le (Real.exp η - Real.exp (e/4)) (Real.exp (e/4)-1-e/4)
  rw [show Real.exp η-Real.exp (e/4)+(Real.exp (e/4)-1-e/4) = Real.exp η-1-e/4 by ring] at htriangle
  calc
    _ ≤ _ := htriangle
    _ ≤ Real.exp (1+3*K) * (K*(3*(s*e^2+1/(N*s)))) + (s*e^2+1/(N*s)) :=
      add_le_add (ht.trans (mul_le_mul_of_nonneg_left (herr.trans (mul_le_mul_of_nonneg_left hsum h0))
        (Real.exp_pos _).le)) (hTaylor.trans hq)
    _ = _ := by dsimp [s]; ring

/-- El resto cúbico del determinante se controla mediante ρ⁴ ≤ ε [teorema_a.tex:13–17]. -/
theorem W_menos_cuarto {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}
    (hσ : EsLatino σ) (hm : m < n) {r : ℝ} (hr : r < 1) (hρ : ‖Centrada σ‖ ≤ r) :
    let b := Centrada σ
    let e := ((bᵀ*b)^2).trace
    |Wfila σ-e/4| ≤ (1-r^2)⁻¹ * (e*Real.sqrt e) := by
  let ρ := ‖Centrada σ‖
  let e := (((Centrada σ)ᵀ*Centrada σ)^2).trace
  have hrho : 0 ≤ ρ := norm_nonneg _
  have h0 : 0 ≤ r := hrho.trans hρ
  have he4 : ρ^4 ≤ e := norma_cuarta_le_traza _
  have he : 0 ≤ e := (by positivity : 0 ≤ ρ^4).trans he4
  obtain ⟨hl,hu,_,_⟩ := cotas_W_traza hσ hm (hρ.trans_lt hr)
  have hden : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr) (by positivity : 0 < 1+r)]
  have hs : ρ^2 ≤ r^2 := pow_le_pow_left₀ hrho hρ _
  have hden' : 0 < 1-ρ^2 := by linarith
  have hΓ : (1-ρ^2)⁻¹ ≤ (1-r^2)⁻¹ := inv_anti₀ hden (by linarith)
  have hrte : ρ^2 ≤ Real.sqrt e := by
    apply (sq_le_sq₀ (sq_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt he, ← pow_mul]
    exact he4
  change |Wfila σ-e/4| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  calc
    _ ≤ (1-ρ^2)⁻¹*e/4-e/4 := sub_le_sub_right hu _
    _ = (1-ρ^2)⁻¹ * (e*ρ^2)/4 := by field_simp; ring
    _ ≤ (1-r^2)⁻¹ * (e*Real.sqrt e)/4 := by gcongr
    _ ≤ _ := by have : 0 ≤ (1-r^2)⁻¹*(e*Real.sqrt e) := by positivity
                linarith

namespace FilaLineal

theorem potencia_tres_medios {N : ℝ} (hN : 0 ≤ N) :
    N^((3:ℝ)/2) = N*Real.sqrt N := by
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add' hN (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem log_primer_orden {N q v C A : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hgrande : 2*C ≤ N) (hv : 0 ≤ v) (hv' : v ≤ A/N)
    (he : |q-1-v| ≤ C/(N*Real.sqrt N)) :
    |Real.log q-v| ≤ (C+2*(C+A)^2)/(N*Real.sqrt N) := by
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hs' : Real.sqrt N ≤ N := by
    nlinarith [Real.sq_sqrt hn.le, mul_nonneg (Real.sqrt_nonneg N) (sub_nonneg.mpr hs)]
  have hden : N ≤ N*Real.sqrt N := le_mul_of_one_le_right hn.le hs
  have h1 : C/(N*Real.sqrt N) ≤ C/N := div_le_div_of_nonneg_left hC hn hden
  have hhalf : C/N ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hq : 1/2 ≤ q := by linarith
  have hq' : 0 < q := by linarith
  have hdev : |q-1| ≤ (C+A)/N := by rw [add_div]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hdev2 : (q-1)^2 ≤ ((C+A)/N)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdev
  have hlog : q-1-Real.log q ≤ 2*((C+A)/N)^2 := calc
    _ ≤ q-1-(1-q⁻¹) := sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hq') _
    _ = (q-1)^2/q := by field_simp
    _ ≤ 2*(q-1)^2 := (div_le_iff₀ hq').mpr (by nlinarith [mul_nonneg (sq_nonneg (q-1)) (show 0 ≤ 2*q-1 by linarith)])
    _ ≤ _ := by linarith
  have hterm : 2*((C+A)/N)^2 ≤ (2*(C+A)^2)/(N*Real.sqrt N) := calc
    _ = (2*(C+A)^2)/(N*N) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hs' hn.le)
  rw [add_div]
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hq',
    show 0 ≤ (2*(C+A)^2)/(N*Real.sqrt N) by positivity]⟩

variable {m n : ℕ}
local notation "Rect" => Fin m → Equiv.Perm (Fin n)

theorem media_constante (hm : m ≤ n) (a : ℝ) : mediaLat m n (fun _ => a) = a := by
  have hL : (L m n : ℝ) ≠ 0 := by exact_mod_cast (L_pos m n hm).ne'
  simp only [mediaLat, sum_const, nsmul_eq_mul]
  change (L m n : ℝ)*a/L m n = a
  field_simp

theorem media_mono {f g : Rect → ℝ} (h : ∀ σ ∈ Lat m n, f σ ≤ g σ) :
    mediaLat m n f ≤ mediaLat m n g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem media_sumar (f g : Rect → ℝ) :
    mediaLat m n (fun σ => f σ+g σ) = mediaLat m n f + mediaLat m n g := by
  simp [mediaLat,sum_add_distrib,add_div]

theorem media_restar (f g : Rect → ℝ) :
    mediaLat m n (fun σ => f σ-g σ) = mediaLat m n f - mediaLat m n g := by
  simp [mediaLat,sum_sub_distrib,sub_div]

theorem media_multiplicar (a : ℝ) (f : Rect → ℝ) :
    mediaLat m n (fun σ => a*f σ) = a*mediaLat m n f := by
  simp [mediaLat,← mul_sum,mul_div_assoc]

/-- Promedio de los errores en el suceso bueno y en su complemento [teorema_a.tex:22–33]. -/
theorem media_error {e F : Rect → ℝ} {G : Rect → Prop} [DecidablePred G]
    (hm : m ≤ n) {K J D P : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hg : ∀ σ ∈ Lat m n, G σ → |F σ-1-e σ/4| ≤ K*(Real.sqrt n*(e σ)^2+1/((n:ℝ)*Real.sqrt n)))
    (hb : ∀ σ ∈ Lat m n, ¬G σ → |F σ-1-e σ/4| ≤ J)
    (hE : mediaLat m n (fun σ => (e σ)^2) ≤ D/(n:ℝ)^2)
    (hP : mediaLat m n (fun σ => if G σ then 0 else 1) ≤ P)
    (hn : 0 < n) :
    |mediaLat m n F-1-mediaLat m n e/4| ≤ K*(D+1)/((n:ℝ)*Real.sqrt n) + J*P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let δ := 1/((n:ℝ)*Real.sqrt n)
  let a (σ : Rect) := F σ-1-(1/4)*e σ
  have hpoint (σ : Rect) (hσ : σ ∈ Lat m n) :
      |a σ| ≤ K*(Real.sqrt n*(e σ)^2+δ) + J*(if G σ then 0 else 1) := by
    by_cases h : G σ
    · simpa [a,δ,h,div_eq_mul_inv,mul_comm] using hg σ hσ h
    · rw [if_neg h, mul_one]
      have hh : |a σ| ≤ J := by simpa [a,div_eq_mul_inv,mul_comm] using hb σ hσ h
      exact hh.trans (le_add_of_nonneg_left (by dsimp [δ]; positivity))
  have ha : |mediaLat m n a| ≤ mediaLat m n (fun σ => |a σ|) := by
    simp only [mediaLat,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hmean := ha.trans (media_mono hpoint)
  simp only [a, media_restar, media_constante hm, media_multiplicar, media_sumar] at hmean
  have hval : Real.sqrt n*(D/(n:ℝ)^2)+δ = (D+1)/((n:ℝ)*Real.sqrt n) := by
    dsimp [δ]
    field_simp
    rw [Real.sq_sqrt hn'.le]
    ring
  have hbound := add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg (n:ℝ))) (le_refl δ)) hK)
    (mul_le_mul_of_nonneg_left hP hJ)
  rw [hval] at hbound
  calc
    _ = |mediaLat m n F - 1 - 1/4*mediaLat m n e| := by congr 1; ring
    _ ≤ _ := hmean.trans hbound
    _ = _ := by ring

end FilaLineal

end Erdos725.Articulo1
