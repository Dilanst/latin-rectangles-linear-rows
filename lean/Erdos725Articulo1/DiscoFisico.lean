import Erdos725Articulo1.ContornoClase

open Finset Matrix Metric
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

noncomputable def cotaPrefactor (M γ : ℝ) :=
  let q := Propagador.radio γ
  Real.exp (M/2+q^2*M/(1-(q*(1-γ))^2))

noncomputable def cotaCoefFisico (M γ : ℝ) := (12*M/γ)^2*(3/2+5*(7*Real.sqrt M/γ)/3)

private theorem bloque_c {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    (Propagador.simetrico D).map Complex.ofRealHom = Diagramas.bloque ((D-U n).map Complex.ofRealHom) := by
  ext a b
  cases a <;> cases b <;> simp [Propagador.simetrico,Diagramas.bloque]

theorem radio_ventana {γ : ℝ} (hg : 0<γ) :
    1+γ/2 ≤ Propagador.radio γ ∧ Propagador.radio γ*(1-γ)<1 := by
  unfold Propagador.radio
  constructor
  · nlinarith only [sq_nonneg γ]
  · nlinarith only [hg,mul_nonneg (sq_nonneg γ) (show 0≤γ+7 by linarith)]

theorem datos_disco_fisico {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hn : 0<n)
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1)
    (hm : ∀ i j, D i j≤M/n) (hgap : ‖D-U n‖≤1-γ) (σ : Fin n → ℝ)
    (hs : ∀i, 0≤σ i ∧ σ i≤1-γ) (htr : ∑ i, (σ i)^2≤M)
    (hdet : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • ((D-U n)ᵀ*(D-U n)).map Complex.ofRealHom).det)
    (z : ℂ) (hz : ‖z‖≤Propagador.radio γ) :
    raizEspectral σ z≠0 ∧ DifferentiableAt ℂ (prefactorVentana σ) z ∧
      DifferentiableAt ℂ (coefFisico D) z ∧ ‖prefactorVentana σ z‖≤cotaPrefactor M γ ∧
      ‖coefFisico D z‖≤cotaCoefFisico M γ := by
  let q := Propagador.radio γ
  let t := q*(1-γ)
  have hq : 0≤q := sq_nonneg _
  have ht0 : 0≤t := mul_nonneg hq (by linarith)
  have ht : t<1 := (radio_ventana hγ).2
  have ht2 : t^2<1 := by nlinarith only [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)]
  have hline i : ‖z‖*|σ i|≤t := by
    rw [abs_of_nonneg (hs i).1]; exact mul_le_mul hz (hs i).2 (hs i).1 hq
  have hu i : ‖z‖^2*(σ i)^2≤t^2 := by
    simpa [mul_pow] using (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (abs_nonneg (σ i))) (hline i) 2)
  obtain ⟨h0,hi⟩ := inversa_raiz_acotada σ ht2 hu
  have hdh := (differentiableAt_const (c:=raizEspectral σ 1)).div
    (derivable_raizEspectral σ z (fun i => (hline i).trans_lt ht)) h0
  have hdb : (1+z • (Propagador.simetrico D).map Complex.ofRealHom).det≠0 := by
    rw [bloque_c,Diagramas.det_bloque]
    have hB : ((D-U n)ᵀ*(D-U n)).map Complex.ofRealHom =
      ((D-U n).map Complex.ofRealHom)ᵀ*(D-U n).map Complex.ofRealHom := by
      rw [Matrix.map_mul,transpose_map]
    rw [← hB,← hdet]
    exact pow_ne_zero _ h0
  refine ⟨h0,hdh,dif_coefFisico D hdb,?_,Propagador.primer_orden_disco hn hD hM hγ hm hg hgap hz⟩
  rw [prefactorVentana,div_eq_mul_inv,norm_mul]
  have ha : ‖raizEspectral σ 1‖ ≤ Real.exp (M/2) :=
    (cota_raizEspectral σ 1).trans (Real.exp_le_exp.mpr (by simpa using (div_le_div_of_nonneg_right htr (by norm_num : (0:ℝ)≤2))))
  have hb := hi.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz _) htr (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg q))
    (sub_nonneg.mpr ht2.le)))
  exact (mul_le_mul ha hb (norm_nonneg _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm

end Erdos725.Articulo1
