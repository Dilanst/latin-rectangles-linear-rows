import Erdos725Articulo1.IntegralMenores
import Erdos725Articulo1.IsometriaPolar
import Erdos725Articulo1.FactoresPolares

open Finset MeasureTheory Matrix ComplexConjugate ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {K : ℕ}

private noncomputable def escala (c : ℂ) (A : Fin K→Fin K→ℝ) (i l : Fin K) := c*(A i l : ℂ)

private theorem covarianza_escalada (A B b : Matrix (Fin K) (Fin K) ℝ) (hab : A*Bᵀ=b) (c : ℂ)
    (i j : Fin K) : ∑ l, escala c B j l * conj (escala (conj c) A i l) = c^2*b i j := by
  simp only [escala,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  rw [← hab,Matrix.mul_apply,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [Matrix.transpose_apply,Complex.ofReal_mul]
  ring

private theorem forma_escala (c : ℂ) (A : Fin K→Fin K→ℝ) (w : EspacioPolar K) (j : Fin K) :
    formaPolar (escala c A) w j = c*∑ l, (A j l : ℂ)*coordenadaPolar w l := by
  simp only [escala,formaPolar,mul_sum,mul_assoc]

private theorem energia_escala (c : ℂ) (A : Fin K→Fin K→ℝ) (σ : Fin K→ℝ)
    (hA : GramPolar A σ) (w : EspacioPolar K) (hv : ∀i, 0≤w.1 i) :
    ∑ i, ‖formaPolar (escala c A) w i‖^2 = ‖c‖^2*energiaExp σ w.1 := by
  simp only [forma_escala,norm_mul,mul_pow,← mul_sum,isometria_polar A σ hA,energia_coordenada_polar w hv,energiaExp]

private theorem forma_centrada (c : ℂ) (A : Fin K→Fin K→ℝ) (hA : ∀ l, ∑ i, A i l=0) (w : EspacioPolar K) :
    ∑ i, formaPolar (escala c A) w i = 0 := by
  simp only [forma_escala,← mul_sum,centra_forma_polar A hA,mul_zero]

theorem cota_producto_polar {σ : Fin K→ℝ} (hs : ∀i, 0≤σ i) (A B : Matrix (Fin K) (Fin K) ℝ)
    (hA : GramPolar A σ) (hB : GramPolar B σ) (ha : ∀ l, ∑ i, A i l=0) (hb : ∀ l, ∑ i, B i l=0)
    (hK : 0<K) (c : ℂ) (w : EspacioPolar K) (hv : ∀i, 0≤w.1 i) :
    ‖productoPolar (escala c B) (escala (conj c) A) w‖ ≤ (1+‖c‖^2*energiaExp σ w.1/K)^K := by
  let F := formaPolar (escala c B) w
  let G := fun i => conj (formaPolar (escala (conj c) A) w i)
  have hf : ∑ i, F i=0 := forma_centrada c B hb w
  have hg : ∑ i, G i=0 := by dsimp [G]; rw [← map_sum,forma_centrada _ A ha,map_zero]
  have hf2 := Diagramas.producto_centrado hK F hf
  rw [show ∑ i, ‖F i‖^2 = _ from energia_escala c B σ hB w hv] at hf2
  have hg2 := Diagramas.producto_centrado hK G hg
  simp only [G,RCLike.norm_conj] at hg2
  rw [energia_escala _ A σ hA w hv,RCLike.norm_conj] at hg2
  let s := (1+‖c‖^2*energiaExp σ w.1/K)^K
  have hE : 0≤energiaExp σ w.1 := sum_nonneg (fun i _ => mul_nonneg (hs i) (hv i))
  have h0 : 0≤s := by dsimp [s]; positivity
  have h1 : (∏ i, ‖1+F i‖)^2 ≤ s := by simpa only [← prod_pow] using hf2
  have h2 : (∏ i, ‖1+G i‖)^2 ≤ s := by simpa only [G,← prod_pow] using hg2
  change ‖(∏ i, (1+F i))*(∏ i, (1+G i))‖ ≤ s
  rw [norm_mul,norm_prod,norm_prod]
  nlinarith only [h1,h2,sq_nonneg ((∏ i, ‖1+F i‖)-(∏ i, ‖1+G i‖))]

private theorem radios_no_negativos (K : ℕ) : ∀ᵐ w ∂leyPolar K, ∀ i, 0≤w.1 i := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have he : ∀ᵐ x ∂expMeasure 1, 0≤x := by
    rw [ae_iff]
    change volume.withDensity (exponentialPDF 1) {x : ℝ | ¬0≤x} = 0
    rw [show {x : ℝ | ¬0≤x}=Set.Iio 0 by ext x; simp,withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have h (i : Fin K) : ∀ᵐ v ∂leyRadios K, 0≤v i :=
    Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin K => expMeasure 1) (i:=i) he
  exact Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_all_iff.mpr h)

private theorem energia_medible (σ : Fin K→ℝ) : Measurable (energiaExp σ) := by unfold energiaExp; fun_prop

private theorem ley_radios_energia (σ : Fin K→ℝ) (f : ℝ→ℝ) (hf : Measurable f) :
    (∫ w : EspacioPolar K, f (energiaExp σ w.1) ∂leyPolar K) = ∫ x, f x ∂leyEnergia σ := by
  rw [leyEnergia,integral_map (energia_medible σ).aemeasurable hf.aestronglyMeasurable,leyPolar,
    integral_fun_fst (f:=fun v => f (energiaExp σ v))]
  simp [leyRadios]

private theorem integrable_dominio_polar (σ : Fin K→ℝ) (hs : ∀i, 0≤σ i) (hs1 : ∀i, σ i<1)
    (hK : 0<K) (z : ℂ) :
    Integrable (fun w : EspacioPolar K => (1+‖z‖*energiaExp σ w.1/K)^K) (leyPolar K) := by
  let C := max 1 ‖z‖
  have hN : 0<(K:ℝ) := by exact_mod_cast hK
  have hE : Integrable (fun w : EspacioPolar K => Real.exp (energiaExp σ w.1)) (leyPolar K) := by
    by_contra h
    have hz := integral_undef h
    rw [ley_radios_energia σ Real.exp Real.continuous_exp.measurable] at hz
    have hm := mgf_energia σ (q:=1) (by simpa using hs1)
    simp only [one_mul] at hm
    rw [hm] at hz
    exact (prod_pos (fun i _ => inv_pos.mpr (sub_pos.mpr (hs1 i)))).ne' hz
  apply (hE.const_mul (C^K)).mono
  · exact (show Measurable (fun w : EspacioPolar K => (1+‖z‖*energiaExp σ w.1/K)^K) by
      unfold energiaExp; fun_prop).aestronglyMeasurable
  filter_upwards [radios_no_negativos K] with w hw
  let X := energiaExp σ w.1
  have hX : 0≤X := sum_nonneg (fun i _ => mul_nonneg (hs i) (hw i))
  have hC1 : 1≤C := le_max_left _ _
  have hC : ‖z‖≤C := le_max_right _ _
  have hc : 0≤C := by linarith
  change ‖(1+‖z‖*X/K)^K‖ ≤ ‖C^K*Real.exp X‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (C*Real.exp (X/K))^K := by
      apply pow_le_pow_left₀ (by positivity)
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (X/K)) hc
      have h' := mul_le_mul_of_nonneg_right hC (div_nonneg hX hN.le)
      rw [mul_div_assoc]
      linarith
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; field_simp

theorem dominio_polar_complejo (b A B : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ)
    (hab : A*Bᵀ=b) (hA : Aᵀ*A=diagonal σ) (hB : Bᵀ*B=diagonal σ)
    (hc : ∀ i, ∑ j, b i j=0) (hr : ∀ j, ∑ i, b i j=0) (hσ : ∀i, 0≤σ i) (hs1 : ∀i, σ i<1)
    (hK : 0<K) (z : ℂ) :
    ‖menoresComplejos b z‖ ≤ ∫ x, (1+‖z‖*x/K)^K ∂leyEnergia σ := by
  obtain ⟨c,hcz⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=2) (by norm_num)
  have hBA : B*Aᵀ=bᵀ := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hab
  have hcenA := centro_factor_polar B A bᵀ σ hBA hB hA hr
  have hcenB := centro_factor_polar A B b σ hab hA hB hc
  have hn : ‖c‖^2=‖z‖ := by rw [← hcz,norm_pow]
  rw [← integral_polar_menores b z (escala c B) (escala (conj c) A) (fun i j => by
    rw [covarianza_escalada A B b hab,hcz])]
  apply (norm_integral_le_integral_norm _).trans
  rw [← ley_radios_energia σ _ (by fun_prop)]
  apply integral_mono_ae (integrable_productoPolar _ _).norm (integrable_dominio_polar σ hσ hs1 hK z)
  filter_upwards [radios_no_negativos K] with w hw
  simpa only [hn] using cota_producto_polar hσ A B (gramPolar_de_matriz A σ hA) (gramPolar_de_matriz B σ hB)
    hcenA hcenB hK c w hw

end Erdos725.Articulo1
