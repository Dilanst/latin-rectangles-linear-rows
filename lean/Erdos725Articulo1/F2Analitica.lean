import Erdos725Articulo1.PolinomiosF2

open Finset Matrix PowerSeries
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

variable {K : ℕ}

private theorem raiz_analitica_origen (σ : Fin K→ℝ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => raizEspectral σ (s*z)) 0 := by
  have h (i : Fin K) : AnalyticAt ℂ (fun z : ℂ => (1-(s*z)^2*(σ i:ℂ)^2)^((1/2:ℝ):ℂ)) 0 := by
    apply AnalyticAt.cpow
    · fun_prop
    · exact analyticAt_const
    · simp [Complex.mem_slitPlane_iff]
  unfold raizEspectral
  generalize (univ : Finset (Fin K)) = S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact analyticAt_const
  | insert i S hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem F2_coeficientes_analiticos (b : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ)
    (hr : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • (bᵀ*b).map Complex.ofRealHom).det)
    (hf : ∀i, ∑j, b i j=0) (hc : ∀j, ∑i, b i j=0) (s : ℂ) (m : ℕ) :
    coefInterpolante (fun z : ℂ => interpolantePolar b σ (s*z)) m =
      s^m*(coeff m (wickFormal b):ℝ) := by
  let J := fun z : ℂ => raizEspectral σ (s*z)
  let P := mapeaF2 s (prefactorFormal b)
  let T := taylorFormal J
  have hJ := raiz_analitica_origen σ s
  have hsq : T^2 = mapeaF2 s (deltaFormal b) := by
    change (taylorFormal J)^2 = _
    rw [pow_two,← multiplicacion_taylorFormal hJ hJ]
    have he (z : ℂ) : J z*J z = (1-(s*z)^2 • (bᵀ*b).map Complex.ofRealHom).det := by
      rw [← sq]; exact hr (s*z)
    change taylorFormal (fun z => J z*J z) = _
    rw [funext he,taylor_determinante_reescalado]
  have ht : constantCoeff T=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [T,J,coefInterpolante]
  have hp : constantCoeff P=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [P,mapeaF2,coeff_rescale,coeff_zero_eq_constantCoeff_apply,constante_prefactor]
  have htP : (T*P)^2=1 := by
    rw [mul_pow,hsq,mul_comm]
    change (mapeaF2 s (prefactorFormal b))^2 * mapeaF2 s (deltaFormal b) = _
    rw [← map_pow,← map_mul,prefactor_cuadrado,map_one]
  have hprod : T*P=1 := by
    have he : (T*P-1)*(T*P+1)=0 := by linear_combination htP
    rcases mul_eq_zero.mp he with h | h
    · exact sub_eq_zero.mp h
    · have h0 := congrArg (constantCoeff (R:=ℂ)) h
      simp [map_add,map_mul,ht,hp] at h0
  have hR : AnalyticAt ℂ (fun z : ℂ => menoresComplejos b (s*z)) 0 := by
    unfold menoresComplejos; fun_prop
  have hF : taylorFormal (fun z : ℂ => interpolantePolar b σ (s*z)) = mapeaF2 s (wickFormal b) := by
    rw [show (fun z : ℂ => interpolantePolar b σ (s*z)) = (fun z : ℂ => menoresComplejos b (s*z)*J z) from rfl,
      multiplicacion_taylorFormal hR hJ,taylor_menores_reescalado,F2_formal b hf hc,map_mul]
    change P*_ * T = _
    calc
      _ = (T*P)*mapeaF2 s (wickFormal b) := by ring
      _ = _ := by rw [hprod,one_mul]
  have hh := congrArg (coeff m) hF
  simpa only [coef_taylorFormal,mapeaF2,RingHom.comp_apply,coeff_rescale,coeff_map,Complex.ofRealHom_eq_coe] using hh

/-- (F2) analítica en el disco cerrado de la clase: los coeficientes de Wick convergen al
polinomio de menores dividido por el prefactor. -/
theorem F2_analitica_disco (b : Matrix (Fin K) (Fin K) ℝ) {γ : ℝ} (hγ : 0<γ)
    (hg : ‖b‖≤1-γ) (hf : ∀i, ∑ j, b i j=0) (hc : ∀j, ∑ i, b i j=0) :
    ∃ σ : Fin K→ℝ, (∀ z, raizEspectral σ z^2=(1-z^2 • (bᵀ*b).map Complex.ofRealHom).det) ∧
      ∀ z : ℂ, ‖z‖≤Propagador.radio γ →
        HasSum (fun m : ℕ => z^m*(coeff m (wickFormal b):ℝ)) (interpolantePolar b σ z) := by
  obtain ⟨σ,A,B,hAB,hA,hB,hs,_⟩ := factorizacion_espectral_polar b
  have hr := raizEspectral_cuadrado b A B σ hAB hA hB
  refine ⟨σ,hr,?_⟩
  intro z hz
  let r := 1+γ/4
  have h1 : 1<r := by dsimp [r]; linarith
  have hq : Propagador.radio γ*(1-γ) ≤ 1-γ/2 := by
    dsimp [Propagador.radio]
    nlinarith only [mul_nonneg (sq_nonneg γ) (show 0≤γ+7 by linarith)]
  have hbound (i : Fin K) : ‖z‖*|σ i| ≤ 1-γ/2 := by
    rw [abs_of_nonneg (hs i).1]
    exact (mul_le_mul hz ((hs i).2.trans hg) (hs i).1 (sq_nonneg _)).trans hq
  let F := fun t : ℂ => interpolantePolar b σ (z*t)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 r) := by
    intro t ht
    have ht' : ‖t‖≤r := by simpa [Metric.mem_ball] using (Metric.ball_subset_closedBall ht)
    have h0 (i : Fin K) : ‖z*t‖*|σ i|<1 := by
      rw [norm_mul,mul_right_comm]
      apply (mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg t)).trans_lt
      have hγ1 := (norm_nonneg b).trans hg
      have hle := mul_le_mul_of_nonneg_left ht' (show 0≤1-γ/2 by linarith)
      dsimp [r] at hle
      nlinarith only [hle,hγ,sq_nonneg γ]
    have ha : DifferentiableAt ℂ (fun u : ℂ => menoresComplejos b u) (z*t) := by
      unfold menoresComplejos; fun_prop
    exact ((ha.mul (derivable_raizEspectral σ _ h0)).comp t (by fun_prop)).differentiableWithinAt
  have ht : (1:ℂ) ∈ Metric.ball 0 r := by simpa [Metric.mem_ball] using h1
  have HH := Complex.hasSum_taylorSeries_on_ball hF ht
  have hcoef (m : ℕ) := F2_coeficientes_analiticos b σ hr hf hc z m
  convert HH using 1
  · ext m
    rw [← hcoef m]
    simp [F,coefInterpolante,div_eq_mul_inv,mul_comm]
  · simp [F]

end Erdos725.Articulo1.Diagramas
