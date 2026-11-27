import Erdos725Articulo1.GammaChernoff

open Set MeasureTheory

namespace Erdos725.Articulo1

private theorem integrable_densidad_gamma (K : ℕ) : IntegrableOn (densidadGamma K) (Ioi 0) := by
  simpa [densidadGamma] using integrable_gamma_potencia (K:=K) (l:=0) (Nat.zero_le _)

theorem probGamma_mono (K : ℕ) {S T : Set ℝ} (hT : MeasurableSet T) (hst : S⊆T) :
    probGamma K S ≤ probGamma K T := by
  apply setIntegral_mono_set ((integrable_densidad_gamma K).mono_set inter_subset_right)
  · filter_upwards [ae_restrict_mem (hT.inter measurableSet_Ioi)] with t ht
    have ht0 : 0<t := ht.2; unfold densidadGamma; positivity
  · exact (inter_subset_inter_left _ hst).eventuallyLE

theorem probGamma_le_uno (K : ℕ) (S : Set ℝ) : probGamma K S ≤ 1 := by
  apply (probGamma_mono K MeasurableSet.univ (subset_univ S)).trans_eq
  simpa [probGamma, mediaGamma, densidadGamma] using mgf_gamma K (a:=0) (by norm_num)

/-- Tiempos positivos que corresponden al exterior de la ventana de K/T. -/
def exteriorGamma (K : ℕ) (δ : ℝ) := {t : ℝ | 0<t ∧ δ < |(K:ℝ)/t-1|}

theorem exteriorGamma_medible (K : ℕ) (δ : ℝ) : MeasurableSet (exteriorGamma K δ) := by
  exact measurableSet_Ioi.inter (measurableSet_lt measurable_const
    (show Measurable (fun t : ℝ => |(K:ℝ)/t-1|) by fun_prop))

theorem ventana_gamma_trasladada (K : ℕ) {δ X : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/4)
    (hK : 2≤δ*(K:ℝ)) (hX : 0≤X) (hXk : X≤δ*K/4) :
    probGamma K ((fun t => t+X) '' exteriorGamma K δ) ≤ 2*Real.exp (-δ^2*K/9) := by
  let k := (K:ℝ)+1
  let L := Iic (k*(1-δ/2))
  let H := Ici (k*(1+δ/2))
  have hk : 0<k := by dsimp [k]; positivity
  have hkn : 0≤(K:ℝ) := by positivity
  have hL : MeasurableSet L := measurableSet_Iic
  have hH : MeasurableSet H := measurableSet_Ici
  have hsub : (fun t => t+X) '' exteriorGamma K δ ⊆ L ∪ H := by
    rintro _ ⟨t,⟨ht,hw⟩,rfl⟩
    rcases lt_abs.mp hw with h | h
    · left
      change t+X ≤ k*(1-δ/2)
      have h1 : t*(1+δ) < K := by
        have := (lt_div_iff₀ ht).mp (show 1+δ < (K:ℝ)/t by linarith)
        linarith
      have h2 : (K:ℝ)/(1+δ) ≤ K*(1-3*δ/4) := by
        apply (div_le_iff₀ (by linarith)).mpr
        have := mul_nonneg (mul_nonneg hkn hδ.le) (show 0≤1-3*δ by linarith)
        nlinarith
      have h3 : t < (K:ℝ)/(1+δ) := (lt_div_iff₀ (by linarith)).mpr h1
      dsimp [k]; linarith
    · right
      change k*(1+δ/2) ≤ t+X
      have h1 : (K:ℝ) < (1-δ)*t := by
        apply (div_lt_iff₀ ht).mp; linarith
      have h2 : k*(1+δ/2) ≤ (K:ℝ)/(1-δ) := by
        apply (le_div_iff₀ (by linarith)).mpr
        dsimp [k]
        nlinarith only [hK,hδ.le,sq_nonneg δ,mul_nonneg hkn (sq_nonneg δ)]
      have h3 : (K:ℝ)/(1-δ) < t := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      linarith
  have hdis : Disjoint L H := by
    apply Set.disjoint_left.mpr
    intro t htl hth
    change t≤k*(1-δ/2) at htl
    change k*(1+δ/2)≤t at hth
    nlinarith only [htl,hth,mul_pos hk hδ]
  have hu : probGamma K (L∪H) = probGamma K L + probGamma K H := by
    unfold probGamma
    rw [union_inter_distrib_right,setIntegral_union]
    · exact hdis.mono inter_subset_left inter_subset_left
    · exact hH.inter measurableSet_Ioi
    · exact (integrable_densidad_gamma K).mono_set inter_subset_right
    · exact (integrable_densidad_gamma K).mono_set inter_subset_right
  have hlow := gamma_chernoff_inferior K (x:=δ/2) (by linarith) (by linarith)
  have hhigh := gamma_chernoff_superior K (x:=δ/2) (by linarith)
  have hl : probGamma K L ≤ Real.exp (-δ^2*K/9) := by
    apply hlow.trans (Real.exp_le_exp.mpr _)
    nlinarith only [mul_nonneg (sq_nonneg δ) hkn,sq_nonneg δ]
  have hh : probGamma K H ≤ Real.exp (-δ^2*K/9) := by
    apply hhigh.trans (Real.exp_le_exp.mpr _)
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg δ) hkn) (show 0≤1-4*δ by linarith),sq_nonneg δ]
  apply (probGamma_mono K (hL.union hH) hsub).trans
  rw [hu,two_mul]
  exact add_le_add hl hh

end Erdos725.Articulo1
