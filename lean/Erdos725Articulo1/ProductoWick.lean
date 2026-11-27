import Erdos725Articulo1.InclinacionWick

open PowerSeries Finset

namespace Erdos725.Articulo1.Diagramas

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def expFormal (x : R) : PowerSeries R := rescale x (PowerSeries.exp R)
noncomputable def doble (f : PowerSeries R) : PowerSeries R := expand 2 (by decide) f

omit [Algebra ℚ R] in
private theorem mapea_reescala {S : Type*} [CommRing S] (f : R →+* S) (x : R) (s : PowerSeries R) :
    PowerSeries.map f (rescale x s) = rescale (f x) (PowerSeries.map f s) := by
  ext n
  simp [coeff_rescale]

omit [Algebra ℚ R] in
private theorem reescala_doble (x : R) (s : PowerSeries R) :
    rescale x (doble s) = doble (rescale (x^2) s) := by
  ext n
  simp only [doble,coeff_rescale,coeff_expand]
  split_ifs with h
  · obtain ⟨k,rfl⟩ := h
    simp [pow_mul]
  · simp

noncomputable def factorFormal (x : R) : PowerSeries R :=
  rescale x (PowerSeries.map (algebraMap ℚ R) serieVertice)

theorem coef_factorFormal (x : R) (d : ℕ) : coeff d (factorFormal x) =
    x^d * algebraMap ℚ R (phi d) := by
  simp [factorFormal,phi,coeff_rescale]

theorem factorFormal_eq (x : R) :
    factorFormal x = (1 + C x * X) * (expFormal (-x) *
      doble (expFormal (algebraMap ℚ R (1/2) * x^2))) := by
  unfold factorFormal serieVertice
  simp only [map_mul,map_add,map_one,PowerSeries.map_X,mapea_reescala,map_exp,map_expand,
    rescale_X,rescale_rescale]
  rw [show rescale x (expand 2 (by decide) (rescale (algebraMap ℚ R (1/2)) (exp R))) =
    _ from reescala_doble x _]
  rw [rescale_rescale]
  simp [expFormal]

theorem expFormal_add (x y : R) : expFormal (x+y) = expFormal x * expFormal y :=
  (exp_mul_exp_eq_exp_add x y).symm

@[simp] theorem expFormal_cero : expFormal (0 : R) = 1 := by simp [expFormal,rescale_zero]

private theorem prod_expFormal {α : Type*} (s : Finset α) (f : α → R) :
    (∏ i ∈ s, expFormal (f i)) = expFormal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,ih,expFormal_add]

variable {ι : Type*} [Fintype ι]

/-- Producto de factores de vértice en una variable auxiliar u; cada coeficiente es
un polinomio en las variables físicas. -/
noncomputable def productoVertice : PowerSeries (Pol ι) :=
  ∏ i : ι, factorFormal (MvPolynomial.X i)

noncomputable def productoLineal : PowerSeries (Pol ι) :=
  ∏ i : ι, (1 + C (MvPolynomial.X i) * X)

noncomputable def sumaVariables : Pol ι := ∑ i : ι, MvPolynomial.X i

/-- Cancelación de la parte cuadrática del peso inclinado. La igualdad es formal y
vale en cada grado antes de evaluar los momentos. -/
theorem cancela_exponencial : productoVertice (ι:=ι) * doble (expFormal potencial) =
    productoLineal * expFormal (-sumaVariables) := by
  classical
  simp only [productoVertice,factorFormal_eq,prod_mul_distrib]
  rw [prod_expFormal]
  rw [show (∏ i : ι, doble (expFormal ((algebraMap ℚ (Pol ι)) (1/2) *
      (MvPolynomial.X i)^2))) = doble (∏ i : ι, expFormal ((algebraMap ℚ (Pol ι)) (1/2) *
      (MvPolynomial.X i)^2)) from (map_prod (expand 2 (by decide)) _ _).symm]
  rw [prod_expFormal]
  let q : Pol ι := ∑ i : ι, (algebraMap ℚ (Pol ι)) (1/2)*(MvPolynomial.X i)^2
  have hq : q + potencial = 0 := by
    rw [potencial,Algebra.smul_def]
    dsimp only [q]
    rw [← mul_sum,← add_mul]
    have he : algebraMap ℚ (Pol ι) (1/2) + algebraMap ℝ (Pol ι) (-1/2) = 0 := by
      rw [IsScalarTower.algebraMap_apply ℚ ℝ (Pol ι),← map_add]
      norm_num
    rw [he,zero_mul]
  have hh : doble (expFormal q) * doble (expFormal potencial) = 1 := by
    change expand 2 (by decide) _ * expand 2 (by decide) _ = 1
    rw [← map_mul,← expFormal_add,hq,expFormal_cero,map_one]
  rw [sum_neg_distrib]
  change (productoLineal * (expFormal (-sumaVariables) * doble (expFormal q))) *
    doble (expFormal potencial) = _
  rw [mul_assoc,mul_assoc,hh,mul_one]

end Erdos725.Articulo1.Diagramas
