import Erdos725Articulo1.GammaVentana

open Set MeasureTheory Finset

namespace Erdos725.Articulo1

private noncomputable def nucleoF4 (K : ℕ) (x t : ℝ) := (1+x/t)^K * densidadGamma K t

private theorem nucleo_integrable (K : ℕ) (x : ℝ) : IntegrableOn (nucleoF4 K x) (Ioi 0) := by
  have h (j : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^j) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show 0<(j:ℝ)+1 by positivity)
  let f := fun (j : ℕ) (t : ℝ) => (x^(K-j)*K.choose j/K.factorial)*(Real.exp (-t)*t^j)
  have hf : IntegrableOn (fun t => ∑ j ∈ range (K+1), f j t) (Ioi 0) :=
    integrable_finset_sum _ (fun j _ => (h j).const_mul _)
  apply hf.congr_fun _ measurableSet_Ioi
  intro t ht
  have ht0 : 0<t := ht
  dsimp [nucleoF4, densidadGamma, f]
  rw [show 1+x/t = (t+x)/t by field_simp, div_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm ((t+x)^K)]
  field_simp
  rw [add_pow]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  field_simp

private theorem nucleo_nonneg (K : ℕ) {x t : ℝ} (hx : 0≤x) (ht : 0<t) : 0≤nucleoF4 K x t := by
  unfold nucleoF4 densidadGamma; positivity

/-- La cota condicional en la variable gamma para cada valor positivo de X. -/
theorem integral_gamma_F4 (K : ℕ) {γ q x : ℝ} (hγ : 0<γ) (hγ1 : γ≤1)
    (hK : 8≤γ*K) (hq : 1+γ/2≤q) (hx : 0≤x) :
    (∫ t in exteriorGamma K (γ/4), (1+x/t)^K * densidadGamma K t) ≤
      2*Real.exp (-γ^2*K/400)*Real.exp (q*x) := by
  let δ := γ/4
  have hd : 0<δ := by dsimp [δ]; positivity
  have hdn : δ≤1/4 := by dsimp [δ]; linarith
  have hdk : 2≤δ*(K:ℝ) := by dsimp [δ]; linarith
  have hn : 0≤(K:ℝ) := by positivity
  rw [traslacion_gamma K (exteriorGamma_medible _ _) (fun _ ht => ht.1) hx]
  by_cases h : x≤δ*K/4
  · have hw := ventana_gamma_trasladada K hd hdn hdk hx h
    have hxq : Real.exp x ≤ Real.exp (q*x) := Real.exp_le_exp.mpr (le_mul_of_one_le_left hx (by linarith))
    have he : Real.exp (-δ^2*K/9) ≤ Real.exp (-γ^2*K/400) := by
      apply Real.exp_le_exp.mpr
      dsimp [δ]
      nlinarith only [mul_nonneg (sq_nonneg γ) hn]
    calc
      _ ≤ Real.exp x*(2*Real.exp (-δ^2*K/9)) := mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
      _ ≤ Real.exp (q*x)*(2*Real.exp (-γ^2*K/400)) := by gcongr
      _ = _ := by ring
  · have hxq : Real.exp x ≤ Real.exp (-γ^2*K/400)*Real.exp (q*x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs := mul_le_mul_of_nonneg_right hq hx
      have hxδ := mul_le_mul_of_nonneg_left (le_of_not_ge h) hγ.le
      dsimp [δ] at hxδ
      nlinarith only [hs,hxδ,mul_nonneg (sq_nonneg γ) hn]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (probGamma_le_uno _ _)).trans
      (hxq.trans (by nlinarith only [mul_pos (Real.exp_pos (-γ^2*K/400)) (Real.exp_pos (q*x))]))

/-- El único insumo probabilístico externo al paso gamma es la mayoración por la ley de X
y la cota de su momento exponencial. La ley puede estar dada en cualquier espacio medible. -/
theorem F4_de_dominio (K : ℕ) {γ q C : ℝ} (hγ : 0<γ) (hγ1 : γ≤1) (hK : 8≤γ*K)
    (hq : 1+γ/2≤q) (μ : Measure ℝ) [SFinite μ] (hx : ∀ᵐ x ∂μ, 0≤x)
    (hi : Integrable (fun x => Real.exp (q*x)) μ)
    (hm : (∫ x, Real.exp (q*x) ∂μ) ≤ Real.exp (C*Real.sqrt K))
    (R : ℝ → ℝ) (hd : ∀ t : ℝ, 0<t → |R ((K:ℝ)/t)| ≤ ∫ x, (1+x/t)^K ∂μ) :
    (∫ t in exteriorGamma K (γ/4), |R ((K:ℝ)/t)| * densidadGamma K t) ≤
      3*Real.exp (-γ^2*K/400+C*Real.sqrt K) := by
  let S := exteriorGamma K (γ/4)
  let ν := (volume : Measure ℝ).restrict S
  let b := 2*Real.exp (-γ^2*K/400)
  have hb : 0<b := by dsimp [b]; positivity
  have hS := exteriorGamma_medible K (γ/4)
  have ht : ∀ᵐ t ∂ν, 0<t := (ae_restrict_mem hS).mono (fun t htt => htt.1)
  have hmeas : Measurable (Function.uncurry (nucleoF4 K)) := by
    change Measurable (fun p : ℝ × ℝ => (1+p.1/p.2)^K * (Real.exp (-p.2)*p.2^K/K.factorial))
    fun_prop
  have hcond (x : ℝ) (hx0 : 0≤x) : (∫ t, nucleoF4 K x t ∂ν) ≤ b*Real.exp (q*x) :=
    integral_gamma_F4 K hγ hγ1 hK hq hx0
  have hpos (x : ℝ) (hx0 : 0≤x) : 0 ≤ ∫ t, nucleoF4 K x t ∂ν :=
    integral_nonneg_of_ae (ht.mono (fun _ htt => nucleo_nonneg K hx0 htt))
  have hnorm (x : ℝ) (hx0 : 0≤x) : (∫ t, ‖nucleoF4 K x t‖ ∂ν) = ∫ t, nucleoF4 K x t ∂ν := by
    apply integral_congr_ae
    filter_upwards [ht] with t htt
    exact Real.norm_of_nonneg (nucleo_nonneg K hx0 htt)
  have hprod : Integrable (Function.uncurry (nucleoF4 K)) (μ.prod ν) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · exact .of_forall (fun x => (nucleo_integrable K x).mono_set (fun _ htS => htS.1))
    · apply (hi.const_mul b).mono (hmeas.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
      filter_upwards [hx] with x hx0
      change ‖∫ t, ‖nucleoF4 K x t‖ ∂ν‖ ≤ ‖b*Real.exp (q*x)‖
      rw [hnorm x hx0, Real.norm_of_nonneg (hpos x hx0),Real.norm_of_nonneg (by positivity)]
      exact hcond x hx0
  calc
    _ ≤ ∫ t, ∫ x, nucleoF4 K x t ∂μ ∂ν := by
      apply integral_mono_of_nonneg
      · filter_upwards [ht] with t ht0
        unfold densidadGamma; positivity
      · exact hprod.integral_prod_right
      · filter_upwards [ht] with t ht0
        dsimp [nucleoF4]
        rw [integral_mul_const]
        apply mul_le_mul_of_nonneg_right (hd t ht0)
        unfold densidadGamma; positivity
    _ = ∫ x, ∫ t, nucleoF4 K x t ∂ν ∂μ := (integral_integral_swap hprod).symm
    _ ≤ ∫ x, b*Real.exp (q*x) ∂μ := integral_mono_ae hprod.integral_prod_left (hi.const_mul _)
      (hx.mono (fun x hx0 => hcond x hx0))
    _ = b*(∫ x, Real.exp (q*x) ∂μ) := integral_const_mul _ _
    _ ≤ b*Real.exp (C*Real.sqrt K) := mul_le_mul_of_nonneg_left hm hb.le
    _ ≤ _ := by dsimp [b]; rw [Real.exp_add]; nlinarith only
        [mul_pos (Real.exp_pos (-γ^2*K/400)) (Real.exp_pos (C*Real.sqrt K))]

end Erdos725.Articulo1
