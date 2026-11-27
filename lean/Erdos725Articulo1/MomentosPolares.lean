import Erdos725Articulo1.EnergiaExponencial

open MeasureTheory ProbabilityTheory AddCircle Finset Set ComplexConjugate

namespace Erdos725.Articulo1

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

abbrev EspacioPolar (K : ℕ) := (Fin K → ℝ) × (Fin K → AddCircle (1:ℝ))
noncomputable def leyRadios (K : ℕ) := Measure.pi (fun _ : Fin K => expMeasure 1)
noncomputable def leyFases (K : ℕ) := Measure.pi (fun _ : Fin K => (haarAddCircle : Measure (AddCircle (1:ℝ))))
noncomputable def leyPolar (K : ℕ) := (leyRadios K).prod (leyFases K)

instance (K : ℕ) : IsProbabilityMeasure (leyRadios K) := by unfold leyRadios; infer_instance
instance (K : ℕ) : IsProbabilityMeasure (leyFases K) := by unfold leyFases; infer_instance
instance (K : ℕ) : IsProbabilityMeasure (leyPolar K) := by unfold leyPolar; infer_instance

noncomputable def coordenadaPolar {K : ℕ} (w : EspacioPolar K) (i : Fin K) : ℂ :=
  (Real.sqrt (w.1 i) : ℂ)*fourier 1 (w.2 i)

private theorem potencia_fase (j : ℕ) (θ : AddCircle 1) : fourier 1 θ ^ j = fourier (j:ℤ) θ := by
  induction j with
  | zero => simp only [pow_zero,Nat.cast_zero,fourier_zero]
  | succ j ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

private theorem ortogonalidad_fases (a b : ℕ) :
    (∫ θ : AddCircle 1, (fourier 1 θ)^a*conj ((fourier 1 θ)^b) ∂haarAddCircle) =
      if a=b then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T:=(1:ℝ)))) (b:ℤ) (a:ℤ)
  rw [ContinuousMap.inner_toLp] at h
  simpa only [potencia_fase,Nat.cast_inj,eq_comm (a:=b) (b:=a)] using h

theorem momento_raiz_exponencial (n : ℕ) :
    (∫ v, Real.sqrt v ^ n ∂expMeasure 1) = Real.Gamma (n/2+1) := by
  rw [integral_exponencial_unidad,Real.Gamma_eq_integral (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0≤t := (show 0<t from ht).le
  dsimp only
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ht0,add_sub_cancel_right,
    show (1/2:ℝ)*n=n/2 by ring,mul_comm]

private theorem integral_radial_compleja (n : ℕ) :
    (∫ v, (Real.sqrt v : ℂ)^n ∂expMeasure 1) = (Real.Gamma (n/2+1) : ℂ) := by
  rw [← momento_raiz_exponencial n,← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]

theorem momento_mixto_polar {K : ℕ} (a b : Fin K → ℕ) :
    (∫ w, ∏ i, (coordenadaPolar w i)^a i*conj ((coordenadaPolar w i)^b i) ∂leyPolar K) =
      if a=b then ∏ i, ((a i).factorial : ℂ) else 0 := by
  let r := fun (v : Fin K → ℝ) => ∏ i, (Real.sqrt (v i) : ℂ)^(a i+b i)
  let p := fun (u : Fin K → AddCircle 1) => ∏ i, (fourier 1 (u i))^a i*conj ((fourier 1 (u i))^b i)
  have he (w : EspacioPolar K) :
      (∏ i, (coordenadaPolar w i)^a i*conj ((coordenadaPolar w i)^b i)) = r w.1*p w.2 := by
    dsimp [r,p]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [coordenadaPolar,mul_pow,map_mul,map_pow,Complex.conj_ofReal,pow_add,fourier_apply]
    ring
  simp_rw [he]
  rw [leyPolar,integral_prod_mul]
  unfold r p leyRadios leyFases
  rw [integral_fintype_prod_eq_prod (fun i (v : ℝ) => (Real.sqrt v : ℂ)^(a i+b i)),
    integral_fintype_prod_eq_prod (fun i (u : AddCircle 1) => (fourier 1 u)^a i*conj ((fourier 1 u)^b i))]
  simp_rw [ortogonalidad_fases,integral_radial_compleja]
  split_ifs with hab
  · subst b
    simp only [ite_true,prod_const_one,mul_one,Nat.cast_add]
    apply prod_congr rfl
    intro i _
    rw [show ((a i:ℝ)+a i)/2+1 = a i+1 by ring,Real.Gamma_nat_eq_factorial,Complex.ofReal_natCast]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
    have hz : (∏ j, if a j=b j then (1:ℂ) else 0)=0 := prod_eq_zero (mem_univ i) (if_neg hi)
    rw [hz,mul_zero]

end Erdos725.Articulo1
