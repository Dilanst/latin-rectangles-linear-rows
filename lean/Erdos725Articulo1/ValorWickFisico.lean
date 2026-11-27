import Erdos725Articulo1.CauchyDiagramas
import Erdos725Articulo1.ReescalaWick
import Erdos725Articulo1.TruncacionClases

open Finset Matrix PowerSeries
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

variable {K : ℕ}

private theorem coef_reescalado (b : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) (m : ℕ) :
    coeff m (serieDiagramas (univ : Finset (Fin K ⊕ Fin K)).toList (nucleoEscalado b s)) =
      terminoInterpolante b s m := by rw [reescala_wickFormal,coeff_rescale]; rfl

theorem valor_wick_espectral (b : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ)
    (hr : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • (bᵀ*b).map Complex.ofRealHom).det)
    (hf : ∀i, ∑j, b i j=0) (hc : ∀j, ∑i, b i j=0)
    {γ s : ℝ} (hγ : 0<γ) (hs : 0<s) (hs1 : s≤1+γ/4) (hσ : ∀i, 0≤σ i ∧ σ i≤1-γ) :
    valorSerie (serieDiagramas (univ : Finset (Fin K ⊕ Fin K)).toList (nucleoEscalado b s)) =
      (interpolantePolar b σ s).re := by
  let r := 1+γ/4
  have h1 : 1<r := by dsimp [r]; linarith
  have hF : DifferentiableOn ℂ (fun t : ℂ => interpolantePolar b σ (s*t)) (Metric.ball 0 r) := by
    intro t ht
    have ht' : ‖t‖≤r := by simpa [Metric.mem_ball] using (Metric.ball_subset_closedBall ht)
    have h0 (i : Fin K) : ‖(s:ℂ)*t‖*|σ i|<1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,abs_of_nonneg (hσ i).1]
      apply (mul_le_mul (mul_le_mul hs1 ht' (norm_nonneg _) (by linarith)) (hσ i).2 (hσ i).1 (by dsimp [r]; positivity)).trans_lt
      dsimp [r]
      nlinarith only [hγ,mul_nonneg (sq_nonneg γ) (show 0≤γ+7 by linarith)]
    have ha : DifferentiableAt ℂ (fun u : ℂ => menoresComplejos b u) (s*t) := by unfold menoresComplejos; fun_prop
    exact ((ha.mul (derivable_raizEspectral σ _ h0)).comp t (by fun_prop)).differentiableWithinAt
  have ht : (1:ℂ) ∈ Metric.ball 0 r := by simpa [Metric.mem_ball] using h1
  have HH := Complex.hasSum_taylorSeries_on_ball hF ht
  have H : HasSum (fun m => (terminoInterpolante b s m : ℂ)) (interpolantePolar b σ s) := by
    convert HH using 1
    · ext m
      rw [show (terminoInterpolante b s m:ℂ) = (s:ℂ)^m*(coeff m (wickFormal b):ℝ) by simp [terminoInterpolante],
        ← F2_coeficientes_analiticos b σ hr hf hc]
      simp [coefInterpolante,div_eq_mul_inv,mul_comm]
    · simp
  have H' := Complex.reCLM.hasSum H
  simpa only [valorSerie,coef_reescalado,Complex.reCLM_apply,Complex.ofReal_re] using H'.tsum_eq

private theorem cota_serie_numerica (v : ℕ→ℝ) (hv : Summable v) {B : ℝ} (N : ℕ)
    (ht : (∑' j : ℕ, |v (N+1+j)|)≤B) :
    |(∑' j : ℕ, v j)-(∑ j ∈ range (N+1), v j)|≤B := by
  have he := hv.sum_add_tsum_nat_add (N+1)
  rw [← he,add_sub_cancel_left]
  have hshift : Summable (fun j : ℕ => v (j+(N+1))) := (summable_nat_add_iff (N+1)).mpr hv
  have hab : Summable (fun j : ℕ => ‖v (j+(N+1))‖) := hshift.norm
  have htriangle := norm_tsum_le_tsum_norm hab
  have heq : (fun j : ℕ => ‖v (j+(N+1))‖)=(fun j : ℕ => |v (N+1+j)|) := by
    funext j
    rw [Real.norm_eq_abs,Nat.add_comm j (N+1)]
  rw [heq] at htriangle
  exact htriangle.trans ht

theorem resto_wick_escalado (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0<K)
    (hD : D ∈ doublyStochastic ℝ (Fin K)) {M γ : ℝ} (hγ : 0<γ)
    (h : ∀ i j, D i j≤M/K) (hg : ‖D-U K‖≤1-γ)
    {s : ℝ} (hs : 0<s) (hs1 : s≤1+γ/4) (N : ℕ) :
    let f := serieDiagramas (univ : Finset (Fin K ⊕ Fin K)).toList (nucleoEscalado (D-U K) s)
    |valorSerie f - sumaInicial f N| ≤
      (4/γ)*(Real.exp (cotaEspectralCola M γ*Real.sqrt K + (Propagador.radio γ)^2*M/2)/(1+γ/4)^N) := by
  obtain ⟨_,_,hq⟩ := cola_analitica_diagramas D hK hD hγ h hg
  obtain ⟨hS,_,ht⟩ := hq s hs hs1
  have hsumm := (Complex.reCLM.hasSum hS).summable
  have hv : Summable (terminoInterpolante (D-U K) s) := by
    simpa only [Complex.reCLM_apply,Complex.ofReal_re] using hsumm
  have hh := cota_serie_numerica (terminoInterpolante (D-U K) s) hv N (ht N)
  simpa only [valorSerie,sumaInicial,coef_reescalado] using hh

end Erdos725.Articulo1.Diagramas
