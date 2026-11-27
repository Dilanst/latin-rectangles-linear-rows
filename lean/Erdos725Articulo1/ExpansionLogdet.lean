import Erdos725Articulo1.JacobiReal
import Erdos725Articulo1.NormaBloque

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

theorem traza_le_dim_norma {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℝ) :
    |Y.trace|≤(Fintype.card ι)*‖Y‖ := by
  have hd (i : ι) : |Y i i|≤‖Y‖ := by
    have hh := forma_cuadratica_le_norma Y (fun j : ι => if j=i then 1 else 0)
    simpa [mul_ite,ite_mul,ite_pow] using hh
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s:=univ) (fun i _ => hd i)).trans_eq (by simp)

/-- Desarrollo cuadrático uniforme del logaritmo de un determinante real. La constante
cúbica por dimensión basta para el error O(n⁻²) de A.9 cuando la norma es O(1/n). -/
theorem resto_logdet_cuadratico {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y : Matrix ι ι ℝ) (hY : ‖Y‖≤1/2) :
    |Real.log (1+Y).det-Y.trace+(Y^2).trace/2| ≤ 2*(Fintype.card ι)*‖Y‖^3 := by
  let f (s : ℝ) := Real.log (1+s • Y).det-s*Y.trace+(s^2/2)*(Y^2).trace
  let L (s : ℝ) := 1+s • Y
  have bound (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
      IsUnit (L s).det ∧ ‖(L s)⁻¹‖≤2 := by
    have hz : ‖-(s • Y)‖≤1/2 := by
      rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans (by rwa [one_mul])
    have htt : ‖-(s • Y)‖<1 := by linarith
    have hu : IsUnit (L s) := by
      simpa [L] using (show IsUnit (1- -(s • Y)) from (Units.oneSub _ htt).isUnit)
    refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp hu,?_⟩
    have hh : (L s)⁻¹ = ∑' m : ℕ, (-(s • Y))^m := by
      dsimp only [L]; rw [Matrix.nonsing_inv_eq_ringInverse]; simpa using (geom_series_eq_inverse _ htt).symm
    rw [hh]
    have h := tsum_geometric_le_of_norm_lt_one _ htt
    simp only [norm_one,sub_self,zero_add] at h
    exact h.trans (by rw [← one_div,div_le_iff₀ (by linarith)]; linarith)
  let A (s : ℝ) := (L s)⁻¹
  let derivF (s : ℝ) := (A s*Y).trace-Y.trace+s*(Y^2).trace
  have hf (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : HasDerivAt f (derivF s) s := by
    have h1 := derivada_logdet_recta 1 Y s (bound s hs).1
    have h2 := (hasDerivAt_id s).mul_const Y.trace
    have h3 := (((hasDerivAt_id s).pow 2).div_const 2).mul_const (Y^2).trace
    convert (h1.sub h2).add h3 using 1
    dsimp [derivF,A,L]; ring
  have hbound (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : |derivF s|≤2*(Fintype.card ι)*‖Y‖^3 := by
    have hV : A s*(L s)=1 := Matrix.nonsing_inv_mul _ (bound s hs).1
    have hpow (m : ℕ) : A s*Y^m+s • (A s*Y^(m+1))=Y^m := by
      have hh := congrArg (fun X : Matrix ι ι ℝ => X*Y^m) hV
      simp only [L,mul_add,mul_one,Matrix.mul_smul,add_mul,Matrix.smul_mul,Matrix.mul_assoc,one_mul,
        ← pow_succ'] at hh
      exact hh
    have h1 := congrArg Matrix.trace (hpow 1)
    have h2 := congrArg Matrix.trace (hpow 2)
    simp only [pow_one,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at h1 h2
    change (A s*Y).trace+s*(A s*Y^2).trace=Y.trace at h1
    change (A s*Y^2).trace+s*(A s*Y^3).trace=(Y^2).trace at h2
    have he : derivF s=s^2*(A s*Y^3).trace := by dsimp [derivF]; linear_combination h1-s*h2
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hnorm : ‖A s*Y^3‖≤2*‖Y‖^3 := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (bound s hs).2 (norm_pow_le _ _) (norm_nonneg _) (by norm_num))
    have hsq : s^2≤1 := by simpa using pow_le_pow_left₀ hs.1 hs.2 2
    calc
      _ ≤ |(A s*Y^3).trace| := by simpa using mul_le_mul_of_nonneg_right hsq (abs_nonneg (A s*Y^3).trace)
      _ ≤ _ := (traza_le_dim_norma _).trans (by nlinarith only [mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg (Fintype.card ι))])
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hf s hs).hasDerivWithinAt) (fun s hs => hbound s hs)
    (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
  simpa [f,Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using hh

end Erdos725.Articulo1

