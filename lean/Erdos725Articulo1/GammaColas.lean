import Erdos725Articulo1.MediaTaylorGamma

open Set MeasureTheory

namespace Erdos725.Articulo1

/-- Probabilidad de un conjunto de tiempos para la gamma de parámetro K+1. -/
noncomputable def probGamma (K : ℕ) (S : Set ℝ) : ℝ :=
  ∫ t in S ∩ Ioi 0, densidadGamma K t

/-- El desplazamiento u=t+X absorbe la potencia del integrando de (F4). -/
theorem traslacion_gamma (K : ℕ) {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ Ioi 0)
    {X : ℝ} (hX : 0≤X) :
    (∫ t in S, (1+X/t)^K*densidadGamma K t) =
      Real.exp X * probGamma K ((fun t => t+X) '' S) := by
  have hsub : (fun t => t+X) '' S ⊆ Ioi 0 := by
    rintro _ ⟨t,ht,rfl⟩
    have ht0 : 0<t := hs ht
    exact add_pos_of_pos_of_nonneg ht0 hX
  rw [probGamma,inter_eq_left.mpr hsub]
  have he := (measurePreserving_add_right (volume : Measure ℝ) X).setIntegral_image_emb
    (Homeomorph.addRight X).isClosedEmbedding.measurableEmbedding (densidadGamma K) S
  rw [he,← integral_const_mul]
  apply setIntegral_congr_fun hm
  intro t ht
  have ht0 : 0<t := hs ht
  dsimp [densidadGamma]
  rw [show -(t+X) = -t + -X by ring, Real.exp_add,Real.exp_neg X]
  rw [show 1+X/t = (t+X)/t by field_simp,div_pow]
  field_simp

theorem mgf_gamma (K : ℕ) {a : ℝ} (ha : a<1) :
    mediaGamma K (fun t => Real.exp (a*t)) = (1/(1-a))^(K+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0<(K:ℝ)+1 by positivity) (show 0<1-a by linarith)
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast] at h
  rw [show (K:ℝ)+1 = ((K+1:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast] at h
  unfold mediaGamma
  have he (t : ℝ) : Real.exp (a*t)*(Real.exp (-t)*t^K/K.factorial) =
      (t^K*Real.exp (-((1-a)*t)))/K.factorial := by
    rw [show -((1-a)*t) = a*t + -t by ring,Real.exp_add]; ring
  simp_rw [he]
  rw [integral_div,h]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero K)

private theorem gamma_mgf_integrable (K : ℕ) {a : ℝ} (ha : a<1) :
    IntegrableOn (fun t => Real.exp (a*t)*densidadGamma K t) (Ioi 0) := by
  by_contra hn
  have hz : mediaGamma K (fun t => Real.exp (a*t)) = 0 := integral_undef hn
  rw [mgf_gamma K ha] at hz
  have hp : 0 < (1/(1-a))^(K+1) := pow_pos (one_div_pos.mpr (sub_pos.mpr ha)) _
  linarith

/-- Cota de Markov exponencial con parámetro de cualquier signo menor que uno. -/
theorem gamma_markov (K : ℕ) (S : Set ℝ) (hS : MeasurableSet S) {a d : ℝ} (ha : a<1)
    (hs : ∀ t ∈ S, a*d ≤ a*t) :
    probGamma K S ≤ Real.exp (-a*d)*(1/(1-a))^(K+1) := by
  let g := fun t : ℝ => Real.exp (a*t)*densidadGamma K t
  have hg : IntegrableOn g (Ioi 0) := gamma_mgf_integrable K ha
  have h0 : IntegrableOn (densidadGamma K) (Ioi 0) := by
    simpa using gamma_mgf_integrable K (a:=0) (by norm_num)
  have hsub : S ∩ Ioi 0 ⊆ Ioi 0 := inter_subset_right
  have hg0 (t : ℝ) (ht : 0<t) : 0 ≤ g t := by dsimp [g,densidadGamma]; positivity
  rw [← mgf_gamma K ha]
  change (∫ t in S ∩ Ioi 0, densidadGamma K t) ≤ Real.exp (-a*d)*(∫ t in Ioi 0, g t)
  calc
    _ ≤ ∫ t in S ∩ Ioi 0, Real.exp (-a*d)*g t := by
      apply integral_mono_ae (h0.mono_set hsub) ((hg.mono_set hsub).const_mul _)
      filter_upwards [ae_restrict_mem (hS.inter measurableSet_Ioi)] with t ht
      dsimp [g]
      rw [← mul_assoc,← Real.exp_add]
      apply le_mul_of_one_le_left
      · have ht0 : 0<t := ht.2; unfold densidadGamma; positivity
      · exact Real.one_le_exp (by linarith [hs t ht.1])
    _ = Real.exp (-a*d)*(∫ t in S ∩ Ioi 0, g t) := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact setIntegral_mono_set hg (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht => hg0 t ht) hsub.eventuallyLE

end Erdos725.Articulo1
