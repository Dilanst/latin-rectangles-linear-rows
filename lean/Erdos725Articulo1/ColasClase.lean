import Erdos725Articulo1.DominioPolar
import Erdos725Articulo1.SeriePropagador
import Erdos725Articulo1.ColaEstatica

open Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {K : ℕ}

noncomputable def cotaEspectralCola (M γ : ℝ) :=
  Propagador.radio γ*Real.sqrt M/(1-Propagador.radio γ*(1-γ))

private theorem datos_clase_polar (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0<K)
    (hD : D ∈ doublyStochastic ℝ (Fin K)) {M : ℝ} (h : ∀ i j, D i j ≤ M/K) :
    (∀ i, ∑ j, (D-U K) i j=0) ∧ (∀j, ∑ i, (D-U K) i j=0) ∧ ((D-U K)ᵀ*(D-U K)).trace≤M := by
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hn : (K:ℝ)≠0 := by exact_mod_cast hK.ne'
  refine ⟨fun i => ?_,fun j => ?_,?_⟩
  · simp [U,sum_sub_distrib,hr,hn]
  · simp [U,sum_sub_distrib,hc,hn]
  · simp only [trace,diag_apply,mul_apply,transpose_apply,Matrix.sub_apply,U,Matrix.of_apply,← sq]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin K, M/K := sum_le_sum fun i _ => Propagador.fila_centrada hK hD h i
      _ = M := by simp; field_simp

private theorem parametros_cola {γ : ℝ} (hγ : 0<γ) :
    1+γ/2 ≤ Propagador.radio γ ∧ Propagador.radio γ*(1-γ)<1 := by
  unfold Propagador.radio
  constructor
  · nlinarith only [sq_nonneg γ]
  · nlinarith only [hγ,mul_nonneg (sq_nonneg γ) (show 0≤γ+7 by linarith)]

theorem cota_menores_disco (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0<K)
    (hD : D ∈ doublyStochastic ℝ (Fin K)) {M γ : ℝ} (hγ : 0<γ)
    (h : ∀ i j, D i j≤M/K) (hg : ‖D-U K‖ ≤ 1-γ) (z : ℂ) (hz : ‖z‖≤Propagador.radio γ) :
    ‖menoresComplejos (D-U K) z‖ ≤ Real.exp (cotaEspectralCola M γ*Real.sqrt K) := by
  let q := Propagador.radio γ
  let θ := q*(1-γ)
  obtain ⟨hqc,hθ⟩ := parametros_cola hγ
  have hq : 0≤q := sq_nonneg _
  have hN : 0<(K:ℝ) := by exact_mod_cast hK
  obtain ⟨σ,A,B,hab,hA,hB,hs,htr⟩ := factorizacion_espectral_polar (D-U K)
  obtain ⟨hr,hc,hm⟩ := datos_clase_polar D hK hD h
  have hqσ (i) : q*σ i≤θ := mul_le_mul_of_nonneg_left ((hs i).2.trans hg) hq
  have hσ1 (i) : σ i<1 := ((hs i).2.trans hg).trans_lt (by linarith)
  apply (dominio_polar_complejo _ A B σ hab hA hB hr hc (fun i => (hs i).1) hσ1 hK z).trans
  apply le_trans _ (cota_mgf_energia σ hq hθ (fun i => (hs i).1) hqσ
    (suma_espectral_de_traza σ (htr.le.trans hm)))
  apply integral_mono_of_nonneg
  · filter_upwards [energia_no_negativa σ (fun i => (hs i).1)] with x hx
    positivity
  · exact mgf_energia_integrable σ (fun i => (hqσ i).trans_lt hθ)
  · filter_upwards [energia_no_negativa σ (fun i => (hs i).1)] with x hx
    calc
      _ ≤ (Real.exp (‖z‖*x/K))^K := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (‖z‖*x/K)]) _
      _ = Real.exp (‖z‖*x) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz hx)

/-- (F4) para todas las matrices de la clase, con los parámetros del apéndice. -/
theorem F4_clase (D : Matrix (Fin K) (Fin K) ℝ) (hD : D ∈ doublyStochastic ℝ (Fin K))
    {M γ : ℝ} (hγ : 0<γ) (hγ1 : γ≤1) (hK : 8≤γ*K) (h : ∀ i j, D i j≤M/K)
    (hg : ‖D-U K‖≤1-γ) :
    (∫ t in exteriorGamma K (γ/4), |polinomioMenores (D-U K) ((K:ℝ)/t)| * densidadGamma K t) ≤
      3*Real.exp (-γ^2*K/400+cotaEspectralCola M γ*Real.sqrt K) := by
  obtain ⟨hq,hθ⟩ := parametros_cola hγ
  have hKn : 0<K := by
    by_contra! h0
    have hzero : K=0 := by omega
    norm_num [hzero] at hK
  have hN : 0<(K:ℝ) := by exact_mod_cast hKn
  obtain ⟨σ,A,B,hab,hA,hB,hs,htr⟩ := factorizacion_espectral_polar (D-U K)
  obtain ⟨hr,hc,hm⟩ := datos_clase_polar D hKn hD h
  have hσ1 (i) : σ i<1 := ((hs i).2.trans hg).trans_lt (by linarith)
  apply F4_de_mayoracion_espectral K σ hγ hγ1 hK hq hθ (fun i => (hs i).1)
    (fun i => mul_le_mul_of_nonneg_left ((hs i).2.trans hg) (sq_nonneg _)) (htr.le.trans hm)
  intro t ht
  have hs0 : 0≤(K:ℝ)/t := by positivity
  have hcota := dominio_polar_complejo _ A B σ hab hA hB hr hc (fun i => (hs i).1) hσ1 hKn (((K:ℝ)/t : ℝ):ℂ)
  rw [menoresComplejos_real,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0] at hcota
  apply hcota.trans_eq
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  field_simp

end Erdos725.Articulo1
