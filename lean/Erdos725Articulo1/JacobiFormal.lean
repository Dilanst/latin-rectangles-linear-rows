import Erdos725Articulo1.SustitucionWick

open Finset PowerSeries Matrix

namespace Erdos725.Articulo1.Diagramas

private theorem dprod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → PowerSeries ℝ) :
    derivative ℝ (∏ i ∈ s, f i) = ∑ i ∈ s, derivative ℝ (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,Derivation.leibniz,ih,sum_insert hi,erase_insert hi]
    simp only [smul_eq_mul,mul_sum]
    rw [add_comm]
    apply congrArg₂ (·+·) (mul_comm ..)
    apply sum_congr rfl
    intro j hj
    have hji : i≠j := ne_of_mem_of_not_mem hj hi |>.symm
    rw [erase_insert_of_ne hji,prod_insert (fun h => hi (mem_of_mem_erase h))]
    ring

theorem jacobi_adjunta {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (PowerSeries ℝ)) :
    derivative ℝ M.det = (M.map (derivative ℝ)*M.adjugate).trace := by
  classical
  let Y := M.map (derivative ℝ)
  have he (i : ι) : (M.updateCol i (fun t => Y t i)).det = (M.adjugate*Y) i i := by
    change M.cramer (fun t => Y t i) i = _
    rw [cramer_eq_adjugate_mulVec]
    rfl
  rw [trace_mul_comm]
  change _ = ∑ i, (M.adjugate*Y) i i
  simp_rw [← he,det_apply']
  rw [map_sum,sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [Derivation.leibniz]
  have hsign (z : ℤ) : derivative ℝ (z : PowerSeries ℝ)=0 := by
    rw [← map_intCast (C : ℝ →+* PowerSeries ℝ) z,derivative_C]
  simp only [hsign,smul_eq_mul,mul_zero,add_zero,dprod,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase univ (fun k => (M.updateCol i (fun t => Y t i)) (σ k) k) (mem_univ i)]
  rw [Matrix.updateCol_self]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [Matrix.updateCol_ne (ne_of_mem_erase hj)]

/-- Identidad formal de Jacobi para un parámetro y una matriz real arbitraria. -/
theorem jacobi_formal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    let T := A.map (C : ℝ →+* PowerSeries ℝ)
    let M := 1+(X : PowerSeries ℝ) • T
    derivative ℝ M.det = M.det*(T*M⁻¹).trace := by
  let T := A.map (C : ℝ →+* PowerSeries ℝ)
  let M := 1+(X : PowerSeries ℝ) • T
  have hu : IsUnit M.det := by
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    have he : (constantCoeff : PowerSeries ℝ →+* ℝ).mapMatrix M = 1 := by
      ext i j; simp [M,T,Matrix.one_apply]
    rw [he,det_one]; exact isUnit_one
  have hd : M.map (derivative ℝ) = T := by
    ext i j
    by_cases e : i=j <;> simp [M,T,e,Matrix.smul_apply,smul_eq_mul,Derivation.leibniz]
  change derivative ℝ M.det = M.det*(T*M⁻¹).trace
  rw [jacobi_adjunta,hd,nonsing_inv_apply _ hu,Matrix.mul_smul,trace_smul,smul_eq_mul,← mul_assoc]
  have he : M.det*(↑hu.unit⁻¹ : PowerSeries ℝ)=1 := by
    calc
      _ = (↑hu.unit : PowerSeries ℝ)*↑hu.unit⁻¹ := congrArg (fun x : PowerSeries ℝ => x*↑hu.unit⁻¹) hu.unit_spec.symm
      _ = _ := hu.unit.mul_inv
  rw [he,one_mul]

end Erdos725.Articulo1.Diagramas
