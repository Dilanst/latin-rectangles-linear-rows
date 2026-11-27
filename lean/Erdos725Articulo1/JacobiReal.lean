import Erdos725Articulo1.Enunciados
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Finset

namespace Erdos725.Articulo1

private theorem derivada_det_identidad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : HasDerivAt (fun t : ℝ => (1+t • A).det) A.trace 0 := by
  let p := (det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX
  have he (t : ℝ) : (1+t • A).det=1+A.trace*t+p.eval t*t^2 := Matrix.det_one_add_smul t A
  simp_rw [he]
  have hId := hasDerivAt_id (0:ℝ)
  have hh := ((hId.const_mul A.trace).const_add 1).add ((p.hasDerivAt 0).mul (hId.pow 2))
  simpa using hh

/-- Derivada exacta de log det a lo largo de una recta de matrices invertibles.
Se usa en la expansión y la comparación de determinantes [ap_delta.tex:50–66]. -/
theorem derivada_logdet_recta {ι : Type*} [Fintype ι] [DecidableEq ι] (P E : Matrix ι ι ℝ)
    (t : ℝ) (ht : IsUnit (P+t • E).det) :
    HasDerivAt (fun s : ℝ => Real.log (P+s • E).det) (((P+t • E)⁻¹*E).trace) t := by
  let L := P+t • E
  let A := L⁻¹*E
  have hinv : L*L⁻¹=1 := Matrix.mul_nonsing_inv _ ht
  have hdet (s : ℝ) : (P+s • E).det=L.det*(1+(s-t) • A).det := by
    rw [← Matrix.det_mul,mul_add,mul_one,Matrix.mul_smul,show L*A=E by dsimp only [A]; rw [← mul_assoc,hinv,one_mul]]
    have hh : L+(s-t) • E=P+s • E := by dsimp [L]; module
    rw [hh]
  have h0 := derivada_det_identidad A
  have hlin := (hasDerivAt_id t).sub_const t
  have hshift : HasDerivAt (fun s : ℝ => (1+(s-t) • A).det) A.trace t := by
    have hbase : HasDerivAt (fun s : ℝ => (1+s • A).det) A.trace ((fun s : ℝ => s-t) t) := by simpa using h0
    simpa using hbase.comp t (h := fun s : ℝ => s-t) hlin
  have hh : HasDerivAt (fun s : ℝ => (P+s • E).det) (L.det*A.trace) t := by
    simp_rw [hdet]
    exact hshift.const_mul _
  have hlog := hh.log ht.ne_zero
  convert hlog using 1
  change A.trace=L.det*A.trace/L.det
  field_simp [show L.det≠0 from ht.ne_zero]

/-- Mayoración del cambio de log det a partir de las trazas de la interpolación. -/
theorem cambio_logdet_recta {ι : Type*} [Fintype ι] [DecidableEq ι] (P E : Matrix ι ι ℝ)
    {C : ℝ} (hi : ∀ t ∈ Set.Icc (0:ℝ) 1, IsUnit (P+t • E).det)
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1, |((P+t • E)⁻¹*E).trace|≤C) :
    |Real.log (P+E).det-Real.log P.det|≤C := by
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (derivada_logdet_recta P E t (hi t h)).hasDerivWithinAt)
    (fun t h => ht t h) (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
  simpa [Real.norm_eq_abs] using hh

end Erdos725.Articulo1

