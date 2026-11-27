import Erdos725Articulo1.FactorVentana

open Finset Matrix Metric
open scoped Matrix.Norms.L2Operator Topology
namespace Erdos725.Articulo1

noncomputable def presupuestoVentana (M γ R : ℝ) : ℝ :=
  let r := γ/2
  let H := cotaPrefactor M γ
  let f := cotaCoefFisico M γ
  let C := cotaEspectralCola M γ
  let cola := 48*Real.exp (C^2/(2*(γ^2/400)))/(γ^2/400)^2
  [R,cola,H,f,H/r,H/r^2,H/r^3,H*f/r,2*H/r^4,2*(H*f)/r^2].foldr max 0

private theorem miembro_le_max (l : List ℝ) (x : ℝ) (hx : x∈l) : x≤l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem presupuesto_pos (M γ R : ℝ) : 0≤presupuestoVentana M γ R := by
  unfold presupuestoVentana
  simp

theorem forma_ventana_completa {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M γ R : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1)
    (h8 : 8≤(n:ℝ)*γ) (hm : ∀i j, D i j≤M/n) (hgap : ‖D-U n‖≤1-γ)
    (σ : Fin n → ℝ) (hsig : ∀i, 0≤σ i ∧ σ i≤1-γ) (htr : ∑ i, (σ i)^2≤M)
    (hdet : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • ((D-U n)ᵀ*(D-U n)).map Complex.ofRealHom).det)
    (hresto : ∀ s : ℝ, |s-1|≤γ/4 → |(interpolantePolar (D-U n) σ s).re-
        (1+(coefFisico D s).re/n)|≤R/(n:ℝ)^2) :
    Nonempty (DatosVentanaGamma D (presupuestoVentana M γ R) (γ/4)) := by
  let r := γ/2
  let A := presupuestoVentana M γ R
  let H := prefactorVentana σ
  let f := coefFisico D
  let B := cotaPrefactor M γ
  let C := cotaCoefFisico M γ
  let T := (D-U n)ᵀ*(D-U n)
  let Hf (z : ℂ) := H z*f z
  have hr : 0<r := by dsimp [r]; positivity
  have hn : 0<n := by
    by_contra! hh
    have h0 : n=0 := by omega
    norm_num [h0] at h8
  have hq := radio_ventana hγ
  have hz (z : ℂ) (hz : z ∈ closedBall 1 r) : ‖z‖≤Propagador.radio γ := by
    have hh := norm_sub_le (z-1) (-1:ℂ)
    rw [mem_closedBall,dist_eq_norm] at hz
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_one] at hh
    dsimp [r] at hz
    linarith [hq.1]
  have hx z hz' := datos_disco_fisico D hn hD hM hγ hg hm hgap σ hsig htr hdet z (hz z hz')
  have hmem (s : ℝ) (hh : |s-1|≤r) : (s:ℂ) ∈ closedBall 1 r := by
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hh
  have hm1 : (1:ℂ)∈closedBall 1 r := mem_closedBall_self hr.le
  have hH1 : H 1=1 := div_self (hx 1 hm1).1
  have hl (s : ℝ) (hs : |s-1|≤r) (i : Fin n) : s^2*(σ i)^2<1 := by
    have hh := hz _ (hmem s hs)
    rw [Complex.norm_real,Real.norm_eq_abs] at hh
    have hi := (mul_le_mul hh (hsig i).2 (hsig i).1 (sq_nonneg _)).trans_lt hq.2
    have hpos : 0 ≤ |s| * σ i := mul_nonneg (abs_nonneg _) (hsig i).1
    simpa [mul_pow] using pow_lt_pow_left₀ hi hpos (show 2≠0 by decide)
  have h1s i : (σ i)^2<1 := by simpa using hl 1 (by simp [hr.le]) i
  have he s hh := prefactor_ventana_real T σ hdet s h1s (hl s hh)
  have hdH : DifferentiableOn ℂ H (closedBall 1 r) := fun z h => (hx z h).2.1.differentiableWithinAt
  have hdF : DifferentiableOn ℂ Hf (closedBall 1 r) :=
    fun z h => ((hx z h).2.1.mul (hx z h).2.2.1).differentiableWithinAt
  have hbH (z) (hh : z∈sphere (1:ℂ) r) := (hx z (sphere_subset_closedBall hh)).2.2.2.1
  have hbF (z) (hh : z∈sphere (1:ℂ) r) : ‖Hf z‖≤B*C := by
    have hh' := (hx z (sphere_subset_closedBall hh)).2.2.2
    exact (norm_mul _ _).le.trans (mul_le_mul hh'.1 hh'.2 (norm_nonneg _) (norm_nonneg _ |>.trans hh'.1))
  have hB : 0≤B := (norm_nonneg _).trans (hx _ hm1).2.2.2.1
  have hC : 0≤C := (norm_nonneg _).trans (hx _ hm1).2.2.2.2
  have hb i : |(coefEnUno H i).re|≤B/r^i := (Complex.abs_re_le_norm _).trans
    ((resto_ventana_cauchy H hr hB hdH hbH).1 i)
  have hf i : |(coefEnUno Hf i).re|≤B*C/r^i := (Complex.abs_re_le_norm _).trans
    ((resto_ventana_cauchy Hf hr (mul_nonneg hB hC) hdF hbF).1 i)
  let co := (48*Real.exp ((cotaEspectralCola M γ)^2/(2*(γ^2/400)))/(γ^2/400)^2)
  let l := [R,co,B,C,B/r,B/r^2,B/r^3,B*C/r,2*B/r^4,2*(B*C)/r^2]
  have hlA (x) (h : x∈l) : x≤A := miembro_le_max l x h
  have hsmall (s : ℝ) (hs : |s-1|≤γ/4) : |s-1|≤r := by dsimp [r]; linarith
  have hfim (s : ℝ) : (f s).im=0 := by rw [show f s = _ from coefFisico_real D s]; exact Complex.ofReal_im _
  have hb1 : |(coefEnUno H 1).re|≤B/r := by simpa only [pow_one] using hb 1
  have hf1 : |(coefEnUno Hf 1).re|≤B*C/r := by simpa only [pow_one] using hf 1
  let W (s : ℝ) := (interpolantePolar (D-U n) σ s).re
  refine ⟨⟨fun s => (H s).re,W,fun s => (f s).re,(coefEnUno H 1).re,(coefEnUno H 2).re,
    (coefEnUno H 3).re,(coefEnUno Hf 1).re,(det_normal_en_unidad D (hgap.trans_lt (by linarith))).1,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact ⟨(Complex.abs_re_le_norm _).trans ((hx _ hm1).2.2.2.2.trans (hlA C (by simp [l]))),
      hb1.trans (hlA (B/r) (by simp [l])),
      (hb 2).trans (hlA _ (by simp [l])), (hb 3).trans (hlA _ (by simp [l])),
      hf1.trans (hlA (B*C/r) (by simp [l]))⟩
  · exact segundo_del_prefactor D σ hr (hgap.trans_lt (by linarith))
      (hdH.analyticAt (closedBall_mem_nhds _ hr)) (fun s hh => he s hh.le)
  · intro s hh
    exact producto_ventana_fisico D σ hdet s h1s (hl _ (hsmall _ hh))
  · intro s hh
    exact (Complex.abs_re_le_norm _).trans (((hx _ (hmem _ (hsmall s hh))).2.2.2.1).trans (hlA B (by simp [l])))
  · intro s hh
    exact (hresto s hh).trans (div_le_div_of_nonneg_right (hlA R (by simp [l])) (sq_nonneg _))
  · intro s hh
    have ht := resto_ventana_real H hr hB hdH hbH s 4 (by dsimp [r]; linarith)
    have h0 : (coefEnUno H 0).re=1 := by simp [coefEnUno,hH1]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hlA (2*B/r^4) (by simp [l])) (by positivity))
    have h4 : |s-1|^4=(s-1)^4 := Even.pow_abs (show Even 4 from ⟨2,rfl⟩) _
    simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,h0,h4] using ht
  · intro s hh
    have ht := resto_ventana_real Hf hr (mul_nonneg hB hC) hdF hbF s 2 (by dsimp [r]; linarith)
    have h0 : (coefEnUno Hf 0).re=(f 1).re := by simp [coefEnUno,Hf,hH1]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hlA (2*(B*C)/r^2) (by simp [l])) (sq_nonneg _))
    have hv : (Hf (s:ℂ)).re=(H s).re*(f s).re := by simp only [Hf,Complex.mul_re,hfim,mul_zero,sub_zero]
    simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,h0,hv,sq_abs,Complex.ofReal_one] using ht
  · exact (cola_ventana_clase D hD hγ hg h8 hm hgap).trans
      (div_le_div_of_nonneg_right (hlA co (by simp [l])) (sq_nonneg _))

end Erdos725.Articulo1
