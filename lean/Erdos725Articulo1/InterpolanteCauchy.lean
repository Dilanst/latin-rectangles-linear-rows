import Erdos725Articulo1.RaizEspectral

open Finset Matrix Metric
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {K : ℕ}

noncomputable def interpolantePolar (b : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ) (z : ℂ) :=
  menoresComplejos b z*raizEspectral σ z

noncomputable def coefInterpolante (F : ℂ→ℂ) (m : ℕ) := iteratedDeriv m F 0 / m.factorial

private theorem analitica_disco (b : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ) (z : ℂ)
    (h : ∀i, ‖z‖*|σ i|<1) : DifferentiableAt ℂ (interpolantePolar b σ) z := by
  unfold interpolantePolar
  apply DifferentiableAt.mul _ (derivable_raizEspectral σ z h)
  unfold menoresComplejos
  fun_prop

/-- Los coeficientes de Taylor y su cola desde N+1 para una función holomorfa en el disco cerrado. -/
theorem cota_cauchy_y_cola (F : ℂ→ℂ) {r H : ℝ} (hr : 1<r)
    (hF : ∀ z : ℂ, ‖z‖≤r → DifferentiableAt ℂ F z) (h : ∀z:ℂ, ‖z‖≤r → ‖F z‖≤H) :
    HasSum (coefInterpolante F) (F 1) ∧
    (∀ m, ‖coefInterpolante F m‖ ≤ H/r^m) ∧
    ∀ N : ℕ, (∑' j : ℕ, ‖coefInterpolante F (N+1+j)‖) ≤ (H/r^N)/(r-1) := by
  have hr0 : 0<r := by linarith
  have hf : DiffContOnCl ℂ F (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr0.ne']
    intro z hz
    exact (hF _ (by simpa [mem_closedBall] using hz)).differentiableWithinAt
  have hcoef (m : ℕ) : ‖coefInterpolante F m‖ ≤ H/r^m := by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr0 hf (fun z hz =>
      h z (by rw [mem_sphere,dist_zero_right] at hz; exact hz.le))
    rw [coefInterpolante,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (show 0<(m.factorial:ℝ) by positivity)).mpr
    exact hc.trans_eq (by ring)
  have h1 : (1 : ℂ) ∈ ball 0 r := by simpa [mem_ball] using hr
  have hsum := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn h1
  refine ⟨?_,hcoef,?_⟩
  · convert hsum using 1
    ext m
    simp [coefInterpolante,div_eq_mul_inv,mul_comm]
  intro N
  have hi : r⁻¹<1 := (inv_lt_one₀ hr0).mpr hr
  have hpow := summable_geometric_of_lt_one (inv_pos.mpr hr0).le hi
  let a := H/r^(N+1)
  have hmaj (j : ℕ) : ‖coefInterpolante F (N+1+j)‖ ≤ a*(r⁻¹)^j := by
    apply (hcoef _).trans_eq
    dsimp [a]; rw [pow_add]; ring
  have hs := (hpow.mul_left a).of_nonneg_of_le (fun j => norm_nonneg _) hmaj
  apply (hs.tsum_le_tsum hmaj (hpow.mul_left a)).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (inv_pos.mpr hr0).le hi]
  dsimp [a]
  rw [pow_succ]
  field_simp

/-- Cotas del prefactor inverso y de los coeficientes del interpolante en el disco de A.3. -/
theorem interpolante_clase_disco (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0<K)
    (hD : D ∈ doublyStochastic ℝ (Fin K)) {M γ : ℝ} (hγ : 0<γ)
    (h : ∀ i j, D i j≤M/K) (hg : ‖D-U K‖≤1-γ) :
    ∃ σ : Fin K→ℝ, (∀z, raizEspectral σ z^2=(1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) ∧
    (∀z : ℂ, ‖z‖≤Propagador.radio γ → ‖raizEspectral σ z‖ ≤ Real.exp ((Propagador.radio γ)^2*M/2)) ∧
    ∀ s : ℝ, 0<s → s≤1+γ/4 →
      let F := fun t : ℂ => interpolantePolar (D-U K) σ (s*t)
      let H := Real.exp (cotaEspectralCola M γ*Real.sqrt K + (Propagador.radio γ)^2*M/2)
      HasSum (coefInterpolante F) (F 1) ∧
      (∀ m : ℕ, ‖coefInterpolante F m‖≤H/(1+γ/4)^m) ∧
      ∀ N : ℕ, (∑' j : ℕ, ‖coefInterpolante F (N+1+j)‖) ≤ (4/γ)*(H/(1+γ/4)^N) := by
  let b := D-U K
  let r := 1+γ/4
  let q := Propagador.radio γ
  have hr : 1<r := by dsimp [r]; linarith
  have hq : 0≤q := sq_nonneg _
  have hθ : q*(1-γ)<1 := by
    dsimp [q,Propagador.radio]
    nlinarith only [hγ,mul_nonneg (sq_nonneg γ) (show 0≤γ+7 by linarith)]
  obtain ⟨σ,A,B,hAB,hA,hB,hs,htr⟩ := factorizacion_espectral_polar b
  have hN : (K:ℝ)≠0 := by exact_mod_cast hK.ne'
  have hM : ∑ i, (σ i)^2 ≤ M := by
    rw [htr]
    simp only [b,trace,diag_apply,mul_apply,transpose_apply,Matrix.sub_apply,U,Matrix.of_apply,← sq]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin K, M/K := sum_le_sum fun i _ => Propagador.fila_centrada hK hD h i
      _ = _ := by simp; field_simp
  have hroot (z : ℂ) (hz : ‖z‖≤q) : ‖raizEspectral σ z‖ ≤ Real.exp (q^2*M/2) := by
    apply (cota_raizEspectral σ z).trans (Real.exp_le_exp.mpr _)
    exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hM
      (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg q)) (by norm_num)
  refine ⟨σ,raizEspectral_cuadrado b A B σ hAB hA hB,hroot,?_⟩
  intro s hs0 hsr
  let F := fun t : ℂ => interpolantePolar b σ (s*t)
  let H := Real.exp (cotaEspectralCola M γ*Real.sqrt K+q^2*M/2)
  have hst (t : ℂ) (ht : ‖t‖≤r) : ‖(s:ℂ)*t‖ ≤ q := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
    change _ ≤ r^2
    rw [sq]
    exact mul_le_mul hsr ht (norm_nonneg _) (by linarith)
  have hd (t : ℂ) (ht : ‖t‖≤r) : DifferentiableAt ℂ F t := by
    apply (analitica_disco b σ ((s:ℂ)*t) _).comp t
    · fun_prop
    · intro i
      rw [abs_of_nonneg (hs i).1]
      exact (mul_le_mul (hst t ht) ((hs i).2.trans hg) (hs i).1 hq).trans_lt hθ
  have hnorm (t : ℂ) (ht : ‖t‖≤r) : ‖F t‖≤H := by
    change ‖_*_‖ ≤ Real.exp (_+_)
    rw [norm_mul,Real.exp_add]
    exact mul_le_mul (cota_menores_disco D hK hD hγ h hg _ (hst t ht)) (hroot _ (hst t ht))
      (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨hS,hC,hT⟩ := cota_cauchy_y_cola F hr hd hnorm
  refine ⟨hS,hC,fun N => (hT N).trans_eq ?_⟩
  dsimp only [r]
  rw [show 1+γ/4-1=γ/4 by ring]
  ring

end Erdos725.Articulo1
