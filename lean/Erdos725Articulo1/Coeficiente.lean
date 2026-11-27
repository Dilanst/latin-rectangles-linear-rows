import Erdos725Articulo1.FilaAnalitica

open Finset Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private noncomputable def hEspectral {n : ℕ} (ev : Fin n → ℝ) (s : ℝ) : ℝ :=
  Real.exp (∑ i, -Real.log (1-s^2*ev i)/2)

private theorem positivos_cerca_uno {n : ℕ} {ev : Fin n → ℝ} (h : ∀ i, ev i < 1) :
    ∀ᶠ s : ℝ in 𝓝 1, ∀ i, 0 < 1-s^2*ev i := by
  apply Filter.eventually_all.mpr
  intro i
  have hc : ContinuousAt (fun s : ℝ => 1-s^2*ev i) 1 := by fun_prop
  exact hc.eventually (lt_mem_nhds (by simpa using sub_pos.mpr (h i)))

private theorem segunda_h_espectral {n : ℕ} {ev : Fin n → ℝ} (h : ∀ i, ev i < 1) :
    deriv (deriv (hEspectral ev)) 1 / hEspectral ev 1 =
      (∑ i, ev i/(1-ev i)) + 2*(∑ i, (ev i/(1-ev i))^2) +
        (∑ i, ev i/(1-ev i))^2 := by
  let H := hEspectral ev
  let a (s : ℝ) := ∑ i, s*ev i/(1-s^2*ev i)
  have hD (s : ℝ) (i : Fin n) :
      HasDerivAt (fun t : ℝ => 1-t^2*ev i) (-(2*s*ev i)) s := by
    convert ((((hasDerivAt_id s).pow 2).mul_const (ev i)).const_sub 1) using 1
    simp
  have hH (s : ℝ) (hs : ∀ i, 0 < 1-s^2*ev i) : HasDerivAt H (H s * a s) s := by
    apply HasDerivAt.exp
    apply HasDerivAt.fun_sum
    intro i _
    convert (((hD s i).log (hs i).ne').neg.div_const 2) using 1
    ring
  have h1 : ∀ i, 0 < 1 - (1:ℝ)^2*ev i := fun i => by simpa using sub_pos.mpr (h i)
  have hnear : deriv H =ᶠ[𝓝 1] fun s => H s * a s :=
    (positivos_cerca_uno h).mono fun s hs => (hH s hs).deriv
  have hA : HasDerivAt a (∑ i, (ev i/(1-ev i) + 2*(ev i/(1-ev i))^2)) 1 := by
    apply HasDerivAt.fun_sum
    intro i _
    convert (((hasDerivAt_id (1:ℝ)).mul_const (ev i)).div (hD 1 i) (h1 i).ne') using 1
    dsimp
    field_simp [ne_of_gt (sub_pos.mpr (h i))]
    ring
  change deriv (deriv H) 1 / H 1 = _
  rw [hnear.deriv_eq, ((hH 1 h1).fun_mul hA).deriv, sum_add_distrib, ← mul_sum]
  have ha : a 1 = ∑ i, ev i/(1-ev i) := by simp [a]
  rw [ha]
  have hp : H 1 ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

noncomputable def conjugadaDiagonal {n : ℕ}
    (V : unitary (Matrix (Fin n) (Fin n) ℝ)) (ev : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Unitary.conjStarAlgAut ℝ _ V (diagonal ev)

private theorem conjugada_mul {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℝ)) (x y : Fin n → ℝ) :
    conjugadaDiagonal V x * conjugadaDiagonal V y = conjugadaDiagonal V (fun i => x i*y i) := by
  unfold conjugadaDiagonal
  rw [← map_mul, diagonal_mul_diagonal]

private theorem conjugada_uno {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℝ)) :
    conjugadaDiagonal V (fun _ => 1) = 1 := by
  unfold conjugadaDiagonal
  rw [diagonal_one, map_one]

private theorem conjugada_potencia {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℝ))
    (x : Fin n → ℝ) (p : ℕ) :
    (conjugadaDiagonal V x)^p = conjugadaDiagonal V (fun i => x i^p) := by
  induction p with
  | zero => simp [conjugada_uno]
  | succ p ih => rw [pow_succ, ih, conjugada_mul]; simp [pow_succ]

private theorem conjugada_resta {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℝ))
    (x : Fin n → ℝ) (c : ℝ) :
    1 - c • conjugadaDiagonal V x = conjugadaDiagonal V (fun i => 1-c*x i) := by
  let e := Unitary.conjStarAlgAut ℝ _ V
  have he : 1 - c • diagonal x = diagonal (fun i => 1 - c * x i) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  change 1 - c • e (diagonal x) = e _
  rw [← map_smul, ← map_one e, ← map_sub, he]

private theorem conjugada_traza {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℝ)) (x : Fin n → ℝ) :
    (conjugadaDiagonal V x).trace = ∑ i, x i := by
  rw [conjugadaDiagonal, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, trace_diagonal]

private theorem conjugada_det {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℝ)) (x : Fin n → ℝ) :
    (conjugadaDiagonal V x).det = ∏ i, x i := by
  rw [conjugadaDiagonal, Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul,
    ← Unitary.coe_star, Unitary.coe_mul_star_self, det_one, one_mul, det_diagonal]

private theorem espectral_real {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    B = conjugadaDiagonal hB.eigenvectorUnitary hB.eigenvalues := by
  simpa [conjugadaDiagonal, Function.comp_def] using hB.spectral_theorem

noncomputable def hDet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : ℝ :=
  (1 - s^2 • B).det ^ (-(1:ℝ)/2)

/-- Fórmula de la derivada segunda en términos de las trazas [clase_b.tex:1–4]. -/
theorem segunda_hDet {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (h : ∀ i, hB.eigenvalues i < 1) :
    let G := (1-B)⁻¹
    deriv (deriv (hDet B)) 1 / hDet B 1 =
      (B*G).trace + 2*(B^2*G^2).trace + (B*G).trace^2 := by
  let V := hB.eigenvectorUnitary
  let x := hB.eigenvalues
  have hspec : B = conjugadaDiagonal V x := espectral_real hB
  have heq : hDet B =ᶠ[𝓝 1] hEspectral x := by
    apply (positivos_cerca_uno h).mono
    intro s hs
    rw [hDet, hspec, conjugada_resta, conjugada_det, Real.rpow_def_of_pos (prod_pos fun i _ => hs i)]
    rw [Real.log_prod (fun i _ => (hs i).ne'), sum_mul]
    unfold hEspectral
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hG : (1-B)⁻¹ = conjugadaDiagonal V (fun i => (1-x i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hspec, ← one_smul ℝ (conjugadaDiagonal V x), conjugada_resta, conjugada_mul]
    have hi (i : Fin n) : 1-x i ≠ 0 := (sub_pos.mpr (h i)).ne'
    simpa [hi] using conjugada_uno V
  dsimp only
  rw [heq.deriv.deriv_eq, heq.eq_of_nhds, segunda_h_espectral h, hG]
  conv_rhs => rw [hspec]
  simp only [pow_two, conjugada_mul, conjugada_traza, div_eq_mul_inv, ← mul_assoc]
  congr 2
  apply congrArg (fun y : ℝ => 2*y)
  apply sum_congr rfl
  intro i _
  dsimp [x]
  ring

theorem gram_semidefinida {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (Aᵀ*A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

theorem espectro_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ (gram_semidefinida A).isHermitian.eigenvalues i ∧
      (gram_semidefinida A).isHermitian.eigenvalues i ≤ ‖A‖^2 := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  have hp := (gram_semidefinida A).eigenvalues_nonneg i
  have hh := spectrum.norm_le_norm_of_mem ((gram_semidefinida A).isHermitian.eigenvalues_mem_spectrum_real i)
  have hn : ‖Aᵀ*A‖ = ‖A‖ ^ 2 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self A
  exact ⟨hp, by simpa [Real.norm_of_nonneg hp, hn] using hh⟩

theorem traza_cuadrada_gram_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((Aᵀ*A)^2).trace ≤ ‖A‖^2 * (Aᵀ*A).trace := by
  let H := (gram_semidefinida A).isHermitian
  let x := H.eigenvalues
  have he : Aᵀ*A = conjugadaDiagonal H.eigenvectorUnitary x := espectral_real H
  rw [he, conjugada_potencia, conjugada_traza, conjugada_traza, mul_sum]
  apply sum_le_sum
  intro i _
  rw [pow_two (x i)]
  exact mul_le_mul_of_nonneg_right (espectro_gram A i).2 (espectro_gram A i).1

private theorem espectro_gram_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ‖A‖ < 1) (i : Fin n) :
    (gram_semidefinida A).isHermitian.eigenvalues i < 1 :=
  (espectro_gram A i).2.trans_lt (by nlinarith [norm_nonneg A, mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖A‖)])

theorem det_uno_menos_gram_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ‖A‖ < 1) :
    0 < (1-Aᵀ*A).det := by
  let H := (gram_semidefinida A).isHermitian
  rw [espectral_real H, ← one_smul ℝ (conjugadaDiagonal _ _), conjugada_resta, conjugada_det]
  exact prod_pos fun i _ => by simpa using sub_pos.mpr (espectro_gram_lt A h i)

/-- Especialización a la matriz de Gram que figura en la definición de fe. -/
theorem segunda_hDet_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ‖A‖ < 1) :
    let B := Aᵀ * A
    let G := (1-B)⁻¹
    deriv (deriv (hDet B)) 1 / hDet B 1 =
      (B*G).trace + 2*(B^2*G^2).trace + (B*G).trace^2 :=
  segunda_hDet (gram_semidefinida A).isHermitian (espectro_gram_lt A h)

/-- Diagonalización simultánea de la matriz simétrica y su resolvente [clase_b.tex:20–24]. -/
theorem matriz_potencias_resolvente {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (h : ∀ i, hB.eigenvalues i < 1) (p q : ℕ) :
    B^p * ((1-B)⁻¹)^q = conjugadaDiagonal hB.eigenvectorUnitary
      (fun i => hB.eigenvalues i^p * ((1-hB.eigenvalues i)⁻¹)^q) := by
  let V := hB.eigenvectorUnitary
  let x := hB.eigenvalues
  have hspec : B = conjugadaDiagonal V x := espectral_real hB
  have hG : (1-B)⁻¹ = conjugadaDiagonal V (fun i => (1-x i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hspec, ← one_smul ℝ (conjugadaDiagonal V x), conjugada_resta, conjugada_mul]
    have hi (i : Fin n) : 1-x i ≠ 0 := (sub_pos.mpr (h i)).ne'
    simpa [hi] using conjugada_uno V
  conv_lhs => rw [hG, hspec, conjugada_potencia, conjugada_potencia, conjugada_mul]

theorem entrada_potencias_resolvente {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (h : ∀ i, hB.eigenvalues i < 1) (p q : ℕ) (i j : Fin n) :
    (B^p * ((1-B)⁻¹)^q) i j = ∑ k,
      hB.eigenvectorUnitary.val i k * hB.eigenvectorUnitary.val j k *
        (hB.eigenvalues k^p * ((1-hB.eigenvalues k)⁻¹)^q) := by
  rw [matriz_potencias_resolvente hB h, conjugadaDiagonal, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  simp only [mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]
  ring

theorem diagonal_potencias_resolvente {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (h : ∀ i, hB.eigenvalues i < 1) (p q : ℕ) (i : Fin n) :
    (B^p * ((1-B)⁻¹)^q) i i = ∑ j,
      (hB.eigenvectorUnitary.val i j)^2 * (hB.eigenvalues j^p * ((1-hB.eigenvalues j)⁻¹)^q) := by
  simpa only [pow_two] using entrada_potencias_resolvente hB h p q i i

/-- Trazas de potencias mixtas de una matriz simétrica y su resolvente [clase_b.tex:20–24]. -/
theorem traza_potencias_resolvente {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (h : ∀ i, hB.eigenvalues i < 1) (p q : ℕ) :
    (B^p * ((1-B)⁻¹)^q).trace = ∑ i, hB.eigenvalues i^p * ((1-hB.eigenvalues i)⁻¹)^q := by
  rw [matriz_potencias_resolvente hB h, conjugada_traza]

/-- Con p=2 y q=1,2 se obtienen las cotas de t y t₂ [clase.tex:35–37]. -/
theorem cotas_traza_resolvente {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ‖A‖ < 1)
    (p q : ℕ) : let B := Aᵀ*A
    (B^p).trace ≤ (B^p * ((1-B)⁻¹)^q).trace ∧
    (B^p * ((1-B)⁻¹)^q).trace ≤ ((1-‖A‖^2)⁻¹)^q * (B^p).trace := by
  dsimp only
  let B := Aᵀ*A
  let H := (gram_semidefinida A).isHermitian
  let x := H.eigenvalues
  change (B^p).trace ≤ _ ∧ _ ≤ _ * (B^p).trace
  have ht : (B^p).trace = ∑ i, x i^p := by
    simpa [B,x,H] using traza_potencias_resolvente H (espectro_gram_lt A h) p 0
  have hden : 0 < 1-‖A‖^2 := by
    nlinarith [norm_nonneg A, mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖A‖)]
  rw [ht, traza_potencias_resolvente H (espectro_gram_lt A h), mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    have hi : 1 ≤ (1-x i)⁻¹ := (one_le_inv₀ (sub_pos.mpr (espectro_gram_lt A h i))).mpr
      (sub_le_self _ (espectro_gram A i).1)
    exact le_mul_of_one_le_right (pow_nonneg (espectro_gram A i).1 p) (one_le_pow₀ hi)
  · apply sum_le_sum
    intro i _
    have hi : (1-x i)⁻¹ ≤ (1-‖A‖^2)⁻¹ :=
      (inv_le_inv₀ (sub_pos.mpr (espectro_gram_lt A h i)) hden).mpr
        (sub_le_sub_left (espectro_gram A i).2 _)
    rw [mul_comm (((1-‖A‖^2)⁻¹)^q)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr (espectro_gram_lt A h i)).le) hi q)
      (pow_nonneg (espectro_gram A i).1 _)

/-- Las cotas para W y la traza cuadrática, antes de promediar [filas.tex:8–13]. -/
theorem cotas_W_traza {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (hm : m < n) (h : ‖Centrada σ‖ < 1) :
    let b := Centrada σ
    let ε := ((bᵀ*b)^2).trace
    ε/4 ≤ Wfila σ ∧ Wfila σ ≤ (1-‖b‖^2)⁻¹*ε/4 ∧
      (Razon m n)^2/n ≤ ε ∧ ε ≤ ‖b‖^2*Razon m n := by
  let b := Centrada σ
  let B := bᵀ * b
  let H := (gram_semidefinida b).isHermitian
  let x := H.eigenvalues
  let V := H.eigenvectorUnitary
  have hB : B = conjugadaDiagonal V x := espectral_real H
  have ht : B.trace = ∑ i, x i := by rw [hB, conjugada_traza]
  have ht2 : (B^2).trace = ∑ i, (x i)^2 := by
    rw [hB, pow_two, conjugada_mul, conjugada_traza]
    simp [pow_two]
  have hlog : Real.log (1-B).det = ∑ i, Real.log (1-x i) := by
    rw [hB, ← one_smul ℝ (conjugadaDiagonal V x), conjugada_resta, conjugada_det,
      Real.log_prod (fun i _ => by simpa using (sub_pos.mpr (espectro_gram_lt b h i)).ne')]
    simp
  have hW : Wfila σ = (∑ i, (-Real.log (1-x i)-x i))/2 := by
    change -(Real.log (1-B).det)/2 - B.trace/2 = _
    rw [hlog, ht, sum_sub_distrib, sum_neg_distrib]
    ring
  have hden : 0 < 1-‖b‖^2 := by
    have hb : ‖b‖ < 1 := h
    nlinarith [norm_nonneg b, mul_pos (sub_pos.mpr hb) (by positivity : 0 < 1+‖b‖)]
  have hscalar (i : Fin n) :
      (x i)^2/2 ≤ -Real.log (1-x i)-x i ∧
      -Real.log (1-x i)-x i ≤ (x i)^2/(2*(1-‖b‖^2)) := by
    have hi := cotas_log_uno_menos (espectro_gram b i).1 (espectro_gram_lt b h i)
    refine ⟨hi.1, hi.2.trans ?_⟩
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith [(espectro_gram b i).2]
  have hl := sum_le_sum (s := univ) (fun i _ => (hscalar i).1)
  have hu := sum_le_sum (s := univ) (fun i _ => (hscalar i).2)
  have hW2 : (∑ i, (-Real.log (1-x i)-x i)) = 2*Wfila σ := by linarith
  rw [← sum_div, ← ht2, hW2] at hl hu
  change (B^2).trace/4 ≤ Wfila σ ∧ Wfila σ ≤ (1-‖b‖^2)⁻¹*(B^2).trace/4 ∧
      _ ≤ (B^2).trace ∧ (B^2).trace ≤ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · calc
      Wfila σ ≤ ((B^2).trace/(2*(1-‖b‖^2)))/2 := by linarith only [hu]
      _ = _ := by field_simp; norm_num
  · rw [show (B^2).trace = _ from traza_gram_cuadrado hσ hm]
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
      (by positivity))
  · rw [← traza_gram hσ hm]
    change (B^2).trace ≤ ‖b‖^2 * B.trace
    rw [ht2, ht, mul_sum]
    apply sum_le_sum
    intro i _
    rw [pow_two (x i)]
    exact mul_le_mul_of_nonneg_right (espectro_gram b i).2 (espectro_gram b i).1

end Erdos725.Articulo1
