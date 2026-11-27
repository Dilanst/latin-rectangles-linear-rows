import Erdos725Articulo1.GammaF4
import Erdos725Articulo1.ProductoCentrado

open Set MeasureTheory ProbabilityTheory Finset

namespace Erdos725.Articulo1

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

theorem integral_exponencial_unidad (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure 1) = ∫ x in Ioi 0, f x*Real.exp (-x) := by
  change (∫ x, f x ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) := by
    unfold exponentialPDF; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 0≤x
  · simp [exponentialPDF_of_nonneg hx,indicator_of_mem (show x∈Set.Ici (0:ℝ) from hx),mul_comm,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · simp [exponentialPDF_of_neg (lt_of_not_ge hx),indicator_of_notMem (show x∉Set.Ici (0:ℝ) from hx)]

theorem mgf_exponencial_unidad {a : ℝ} (ha : a<1) :
    (∫ x, Real.exp (a*x) ∂expMeasure 1) = (1-a)⁻¹ := by
  rw [integral_exponencial_unidad]
  simpa [mediaGamma] using mgf_gamma 0 ha

private theorem exponencial_unidad_no_negativa : ∀ᵐ x ∂expMeasure 1, 0≤x := by
  rw [ae_iff]
  change volume.withDensity (exponentialPDF 1) {x : ℝ | ¬0≤x} = 0
  rw [show {x : ℝ | ¬0≤x} = Set.Iio 0 by ext x; simp, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

noncomputable def energiaExp {K : ℕ} (σ : Fin K → ℝ) (v : Fin K → ℝ) := ∑ i, σ i*v i

private theorem energiaExp_medible {K : ℕ} (σ : Fin K → ℝ) : Measurable (energiaExp σ) := by
  unfold energiaExp; fun_prop

/-- La ley de X es la imagen de K exponenciales independientes de media uno. -/
noncomputable def leyEnergia {K : ℕ} (σ : Fin K → ℝ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin K => expMeasure 1)).map (energiaExp σ)

instance {K : ℕ} (σ : Fin K → ℝ) : IsProbabilityMeasure (leyEnergia σ) where
  measure_univ := by rw [leyEnergia,Measure.map_apply (energiaExp_medible σ) MeasurableSet.univ]; simp

theorem energia_no_negativa {K : ℕ} (σ : Fin K → ℝ) (hs : ∀i, 0≤σ i) :
    ∀ᵐ x ∂leyEnergia σ, 0≤x := by
  rw [leyEnergia, ae_map_iff (energiaExp_medible σ).aemeasurable measurableSet_Ici]
  have h (i : Fin K) : ∀ᵐ v ∂Measure.pi (fun _ : Fin K => expMeasure 1), 0≤v i :=
    Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin K => expMeasure 1) (i:=i) exponencial_unidad_no_negativa
  filter_upwards [ae_all_iff.mpr h] with v hv
  exact sum_nonneg fun i _ => mul_nonneg (hs i) (hv i)

theorem mgf_energia {K : ℕ} (σ : Fin K → ℝ) {q : ℝ} (h : ∀ i, q*σ i<1) :
    (∫ x, Real.exp (q*x) ∂leyEnergia σ) = ∏ i, (1-q*σ i)⁻¹ := by
  rw [leyEnergia,integral_map (energiaExp_medible σ).aemeasurable (by fun_prop)]
  have he (v : Fin K → ℝ) : Real.exp (q*energiaExp σ v) = ∏ i, Real.exp ((q*σ i)*v i) := by
    simp [energiaExp,mul_sum,Real.exp_sum,mul_assoc]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => Real.exp ((q*σ i)*t))]
  exact prod_congr rfl fun i _ => mgf_exponencial_unidad (h i)

theorem mgf_energia_integrable {K : ℕ} (σ : Fin K → ℝ) {q : ℝ} (h : ∀ i, q*σ i<1) :
    Integrable (fun x => Real.exp (q*x)) (leyEnergia σ) := by
  by_contra hn
  have hz := integral_undef hn
  rw [mgf_energia σ h] at hz
  exact (prod_pos (fun i _ => inv_pos.mpr (sub_pos.mpr (h i)))).ne' hz

theorem cota_mgf_energia {K : ℕ} (σ : Fin K → ℝ) {q θ M : ℝ} (hq : 0≤q) (hθ : θ<1)
    (hs : ∀ i, 0≤σ i) (hσ : ∀i, q*σ i≤θ) (hn : ∑ i, σ i ≤ Real.sqrt M*Real.sqrt K) :
    (∫ x, Real.exp (q*x) ∂leyEnergia σ) ≤ Real.exp ((q*Real.sqrt M/(1-θ))*Real.sqrt K) := by
  rw [mgf_energia σ (fun i => (hσ i).trans_lt hθ)]
  apply (Diagramas.producto_espectral (fun i => q*σ i) hθ (fun i => mul_nonneg hq (hs i)) hσ).trans
  apply Real.exp_le_exp.mpr
  rw [← mul_sum]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hq) (sub_nonneg.mpr hθ.le)).trans_eq (by ring)

theorem suma_espectral_de_traza {K : ℕ} (σ : Fin K → ℝ) {M : ℝ} (hm : ∑ i, (σ i)^2 ≤ M) :
    ∑ i, σ i ≤ Real.sqrt M*Real.sqrt K := by
  have hM : 0≤M := (sum_nonneg (fun i _ => sq_nonneg (σ i))).trans hm
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=σ)
  simp only [card_univ,Fintype.card_fin] at h
  have he : (Real.sqrt M*Real.sqrt K)^2 = M*K := by
    rw [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt (Nat.cast_nonneg K)]
  nlinarith only [h,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg K),he,
    mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg (K:ℝ))]

/-- (F4) para la ley producto exponencial del apéndice, a partir del dominio puntual
de ℛ. Las cotas de la transformada y de la ventana están incorporadas. -/
theorem F4_de_mayoracion_espectral (K : ℕ) (σ : Fin K → ℝ) {γ q θ M : ℝ} (hγ : 0<γ) (hγ1 : γ≤1)
    (hK : 8≤γ*K) (hq : 1+γ/2≤q) (hθ : θ<1) (hs : ∀i, 0≤σ i) (hσ : ∀i, q*σ i≤θ)
    (hm : ∑ i, (σ i)^2 ≤ M) (R : ℝ → ℝ)
    (hd : ∀ t : ℝ, 0<t → |R ((K:ℝ)/t)| ≤ ∫ x, (1+x/t)^K ∂leyEnergia σ) :
    (∫ t in exteriorGamma K (γ/4), |R ((K:ℝ)/t)| * densidadGamma K t) ≤
      3*Real.exp (-γ^2*K/400+(q*Real.sqrt M/(1-θ))*Real.sqrt K) :=
  F4_de_dominio K hγ hγ1 hK hq (leyEnergia σ) (energia_no_negativa σ hs)
    (mgf_energia_integrable σ (fun i => (hσ i).trans_lt hθ))
    (cota_mgf_energia σ (by linarith) hθ hs hσ (suma_espectral_de_traza σ hm)) R hd

end Erdos725.Articulo1
