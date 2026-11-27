import Erdos725Articulo1.SustitucionWick

open Matrix Finset MeasureTheory

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def factorVertice (x : ℝ) : ℝ := (1+x) * Real.exp (-x + x^2/2)

private def precisionCuad (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)

noncomputable def covCambio (S : Matrix ι ι ℝ) := S * (1+S)⁻¹

private theorem inversa_cambio (S : Matrix ι ι ℝ) (hs : IsUnit S.det) (hi : IsUnit (1+S).det) :
    (S⁻¹+1) * covCambio S = 1 := by
  rw [covCambio, ← Matrix.mul_assoc, add_mul, nonsing_inv_mul _ hs, one_mul,
    mul_nonsing_inv _ hi]

omit [DecidableEq ι] in
private theorem desplaza (P : Matrix ι ι ℝ) (μ x : ι → ℝ) (hp : Pᵀ=P)
    (hμ : P *ᵥ μ = (fun _ => 1)) :
    precisionCuad P (x-μ) = precisionCuad P x - 2*(∑ i, x i) + ∑ i, μ i := by
  have hr : μ ᵥ* P = (fun _ => 1) := by
    rw [← hp, vecMul_transpose, hμ]
  have hh : μ ⬝ᵥ (P *ᵥ x) = ∑ i, x i := by
    rw [dotProduct_mulVec,hr]
    simp [dotProduct]
  unfold precisionCuad
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hμ,hh]
  simp [dotProduct]
  ring

omit [DecidableEq ι] in
private theorem suma_exponente (x : ι → ℝ) :
    (∑ i, (-x i + x i ^ 2 / 2)) = -(∑ i, x i) + (x ⬝ᵥ x)/2 := by
  simp only [sum_add_distrib,sum_neg_distrib,sum_div,dotProduct,pow_two]

/-- Identidad de los integrandos tras trasladar x a y+μ [ap_colas.tex:69–75]. -/
theorem cuadrado_gauss (S : Matrix ι ι ℝ) (hS : Sᵀ=S) (hs : IsUnit S.det)
    (hi : IsUnit (1+S).det) (y : ι → ℝ) :
    let C := covCambio S
    let μ := C *ᵥ (fun _ => 1)
    let x := y+μ
    (∏ i, (1+x i)) * Real.exp (-(x ⬝ᵥ (S⁻¹ *ᵥ x))/2) =
    Real.exp ((∑ i, μ i)/2) * ((∏ i, factorVertice (x i)) * Real.exp (-(y ⬝ᵥ (C⁻¹ *ᵥ y))/2)) := by
  dsimp only
  let C := covCambio S
  let μ := C *ᵥ (fun _ => 1)
  let x := y+μ
  change (∏ i, (1+x i)) * Real.exp (-(precisionCuad S⁻¹ x)/2) =
    Real.exp ((∑ i, μ i)/2) * ((∏ i, factorVertice (x i)) * Real.exp (-(precisionCuad C⁻¹ y)/2))
  have hinv := inversa_cambio S hs hi
  have hci : C⁻¹ = S⁻¹+1 := inv_eq_left_inv hinv
  have hμ : (S⁻¹+1) *ᵥ μ = (fun _ => 1) := by
    dsimp [μ,C]
    rw [mulVec_mulVec,hinv,one_mulVec]
  have hp : (S⁻¹+1)ᵀ = S⁻¹+1 := by rw [transpose_add,transpose_nonsing_inv,hS,transpose_one]
  have hz := desplaza (S⁻¹+1) μ x hp hμ
  have he : x-μ = y := add_sub_cancel_right y μ
  rw [he] at hz
  have hq : precisionCuad (S⁻¹+1) x = precisionCuad S⁻¹ x + x ⬝ᵥ x := by
    simp [precisionCuad,add_mulVec,dotProduct_add]
  rw [hci,hz,hq]
  simp only [factorVertice,prod_mul_distrib,← Real.exp_sum,suma_exponente]
  rw [show ∀ e f g p : ℝ, Real.exp e * ((p*Real.exp f)*Real.exp g) =
      p*Real.exp (e+f+g) from fun e f g p => by rw [Real.exp_add,Real.exp_add]; ring]
  congr 2
  ring

/-- La integral con la densidad normal en coordenadas, para una matriz de covarianza S. -/
noncomputable def mediaGauss (S : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹ ^ Fintype.card ι * (Real.sqrt S.det)⁻¹ *
  ∫ x : ι → ℝ, F x * Real.exp (-(x ⬝ᵥ (S⁻¹ *ᵥ x))/2)

/-- Cambio gaussiano exacto previo a la comparación formal de coeficientes.
Las matrices de covarianza definidas positivas verifican las tres premisas. -/
theorem cambio_gauss (S : Matrix ι ι ℝ) (hS : Sᵀ=S) (hs : 0<S.det) (hi : 0<(1+S).det) :
    let C := covCambio S
    let μ := C *ᵥ (fun _ => 1)
    mediaGauss S (fun x => ∏ i, (1+x i)) =
    (Real.sqrt (1+S).det)⁻¹ * Real.exp ((∑ i, μ i)/2) *
      mediaGauss C (fun y => ∏ i, factorVertice ((y+μ) i)) := by
  dsimp only
  let C := covCambio S
  let μ := C *ᵥ (fun _ => 1)
  let F (x : ι → ℝ) := (∏ i, (1+x i)) * Real.exp (-(x ⬝ᵥ (S⁻¹ *ᵥ x))/2)
  let G (y : ι → ℝ) := (∏ i, factorVertice ((y+μ) i)) * Real.exp (-(y ⬝ᵥ (C⁻¹ *ᵥ y))/2)
  have hh (y : ι → ℝ) : F (y+μ) = Real.exp ((∑ i, μ i)/2) * G y :=
    cuadrado_gauss S hS (isUnit_iff_ne_zero.mpr hs.ne') (isUnit_iff_ne_zero.mpr hi.ne') y
  have ht : (∫ x, F x) = Real.exp ((∑ i, μ i)/2) * ∫ y, G y := by
    rw [← integral_add_right_eq_self F μ]
    simp only [hh,integral_const_mul]
  have hd : C.det = S.det / (1+S).det := by
    simp [C,covCambio,det_mul,det_nonsing_inv,Ring.inverse_eq_inv,div_eq_mul_inv]
  have hn : (Real.sqrt (1+S).det)⁻¹ * (Real.sqrt C.det)⁻¹ = (Real.sqrt S.det)⁻¹ := by
    rw [hd,Real.sqrt_div hs.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hs),ne_of_gt (Real.sqrt_pos.2 hi)]
  unfold mediaGauss
  change _ * _ * (∫ x, F x) = (Real.sqrt (1+S).det)⁻¹ * _ * (_ * (Real.sqrt C.det)⁻¹ * ∫ y, G y)
  rw [ht, ← hn]
  ring

end Erdos725.Articulo1.Diagramas
