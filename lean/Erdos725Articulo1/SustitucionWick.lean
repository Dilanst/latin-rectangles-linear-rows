import Erdos725Articulo1.WickMenores

open Matrix Finset

namespace Erdos725.Articulo1.Diagramas

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def bloque (b : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 b bᵀ 0

/-- Determinante tras la sustitución Σ=z B₀, sobre un anillo conmutativo. -/
theorem det_bloque (b : Matrix ι ι R) (z : R) :
    (1 + z • bloque b).det = (1 - z ^ 2 • (bᵀ * b)).det := by
  have he : 1 + z • bloque b = fromBlocks 1 (z • b) (z • bᵀ) 1 := by
    ext i j
    cases i <;> cases j <;> simp [bloque, Matrix.one_apply]
  rw [he, det_fromBlocks_one₁₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

omit [DecidableEq ι] in
theorem centrado_bloque (b : Matrix ι ι R) (z : R) (hf : ∀ i, ∑ j, b i j = 0)
    (hc : ∀ j, ∑ i, b i j = 0) : (z • bloque b) *ᵥ (fun _ => 1) = 0 := by
  ext a
  cases a <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, bloque, ← mul_sum, hf, hc]

/-- Si Σv=0, la media desplazada Σ(I+Σ)⁻¹v del cambio gaussiano se anula. -/
theorem media_resolvente_cero (S : Matrix ι ι R) (v : ι → R) (h : S *ᵥ v = 0)
    (hu : IsUnit (1+S).det) : (S * (1+S)⁻¹) *ᵥ v = 0 := by
  have h1 : (1+S) *ᵥ v = v := by rw [add_mulVec,one_mulVec,h,add_zero]
  have h2 := congrArg (fun w => (1+S)⁻¹ *ᵥ w) h1
  change (1+S)⁻¹ *ᵥ ((1+S) *ᵥ v) = (1+S)⁻¹ *ᵥ v at h2
  rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec] at h2
  rwa [← mulVec_mulVec, ← h2]

/-- La covarianza formal con parámetro X, sin término constante. -/
noncomputable def sigmaFormal (b : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) (PowerSeries R) :=
  (PowerSeries.X : PowerSeries R) • bloque (b.map (PowerSeries.C : R →+* PowerSeries R))

theorem unidad_formal (b : Matrix ι ι R) : IsUnit (1 + sigmaFormal b).det := by
  refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
  have he : (1 + sigmaFormal b).map (PowerSeries.constantCoeff : PowerSeries R →+* R) = 1 := by
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, sigmaFormal]
  rw [RingHom.map_det]
  change IsUnit ((1 + sigmaFormal b).map (PowerSeries.constantCoeff : PowerSeries R →+* R)).det
  rw [he, det_one]
  exact isUnit_one

/-- Anulación de las patas externas después de la sustitución formal del artículo. -/
theorem media_formal_cero (b : Matrix ι ι R) (hf : ∀ i, ∑ j, b i j = 0)
    (hc : ∀ j, ∑ i, b i j = 0) :
    (sigmaFormal b * (1+sigmaFormal b)⁻¹) *ᵥ (fun _ => 1) = 0 := by
  apply media_resolvente_cero _ _ _ (unidad_formal b)
  apply centrado_bloque (b.map (PowerSeries.C : R →+* PowerSeries R)) (PowerSeries.X : PowerSeries R)
  · intro i
    simp [Matrix.map_apply, ← map_sum, hf]
  · intro j
    simp [Matrix.map_apply, ← map_sum, hc]

end Erdos725.Articulo1.Diagramas
