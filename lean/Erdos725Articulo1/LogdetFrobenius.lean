import Erdos725Articulo1.ExpansionLogdet

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

noncomputable def energiaFrobenius {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Matrix ι κ ℝ) :=
  ∑ i, ∑ j, (D i j)^2

theorem energia_frobenius_no_neg {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Matrix ι κ ℝ) :
    0≤energiaFrobenius D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem frobenius_producto_izquierdo {ι : Type*} [Fintype ι] [DecidableEq ι] (A Y : Matrix ι ι ℝ) :
    energiaFrobenius (A*Y)≤‖A‖^2*energiaFrobenius Y := by
  have he (j : ι) : ∑ i, ((A*Y) i j)^2≤‖A‖^2*∑ i, (Y i j)^2 := by
    let x := (EuclideanSpace.equiv ι ℝ).symm (fun i => Y i j)
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (Matrix.l2_opNorm_mulVec A x)
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
    simpa only [Real.norm_eq_abs,sq_abs] using h
  dsimp only [energiaFrobenius]
  rw [sum_comm,sum_comm (f:=fun i j => Y i j^2),mul_sum]
  exact sum_le_sum fun j _ => he j

private theorem traza_frobenius_dos {ι : Type*} [Fintype ι] [DecidableEq ι] (A Y : Matrix ι ι ℝ) (ha : ‖A‖≤2) :
    |(A*Y*Y).trace|≤2*energiaFrobenius Y := by
  let F := A*Y
  have h : energiaFrobenius F≤4*energiaFrobenius Y := (frobenius_producto_izquierdo A Y).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_left₀ (norm_nonneg A) ha 2]) (energia_frobenius_no_neg _))
  calc
    _ ≤ ∑ i, ∑ j, |F i j*Y j i| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => abs_sum_le_sum_abs (fun j => F i j*Y j i) univ)
    _ ≤ ∑ i, ∑ j, ((F i j)^2/4+(Y j i)^2) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      apply abs_le.mpr
      constructor <;> nlinarith only [sq_nonneg (F i j-2*Y j i),sq_nonneg (F i j+2*Y j i)]
    _ = energiaFrobenius F/4+energiaFrobenius Y := by
      simp only [sum_add_distrib,← sum_div,energiaFrobenius]
      rw [sum_comm (f:=fun i j => Y j i^2)]
    _ ≤ _ := by linarith only [h]

/-- Resto lineal del logaritmo del determinante en norma de Frobenius al cuadrado.
La constante es uno incluso para una matriz real sin simetría [parte_04.tex:84–94]. -/
theorem resto_logdet_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y : Matrix ι ι ℝ) (hY : ‖Y‖≤1/2) :
    |Real.log (1-Y).det+Y.trace|≤energiaFrobenius Y := by
  let L (s : ℝ) := 1-s • Y
  let A (s : ℝ) := (L s)⁻¹
  let K := energiaFrobenius Y
  let f (s : ℝ) := Real.log (L s).det+s*Y.trace
  have bound (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : IsUnit (L s).det ∧ ‖A s‖≤2 := by
    have hz : ‖s • Y‖≤1/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans (by rwa [one_mul])
    have hv : ‖s • Y‖<1 := by linarith
    refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp (Units.oneSub _ hv).isUnit,?_⟩
    have he : A s=∑' m : ℕ, (s • Y)^m := by
      dsimp only [A,L]; rw [Matrix.nonsing_inv_eq_ringInverse]; exact (geom_series_eq_inverse _ hv).symm
    rw [he]
    have h := tsum_geometric_le_of_norm_lt_one _ hv
    simp only [norm_one,sub_self,zero_add] at h
    exact h.trans (by rw [← one_div,div_le_iff₀ (by linarith)]; linarith)
  have hf (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : HasDerivAt f (-(s*(A s*Y*Y).trace)) s := by
    have hunit : IsUnit (1+s • (-Y)).det := by simpa [L,sub_eq_add_neg] using (bound s hs).1
    have h := derivada_logdet_recta 1 (-Y) s hunit
    have h1 := h.add ((hasDerivAt_id s).mul_const Y.trace)
    have hi : A s*L s=1 := nonsing_inv_mul _ (bound s hs).1
    have he := congrArg (fun M : Matrix ι ι ℝ => M*Y) hi
    change (A s*(1-s • Y))*Y=1*Y at he
    rw [mul_sub,mul_one,Matrix.mul_smul,sub_mul,Matrix.smul_mul,one_mul] at he
    have ht := congrArg Matrix.trace he
    simp only [trace_sub,trace_smul,smul_eq_mul] at ht
    convert h1 using 1
    · ext t; simp [f,L,sub_eq_add_neg]
    · simp only [smul_neg,← sub_eq_add_neg,mul_neg,trace_neg]
      change _ = -(A s*Y).trace+_
      linarith only [ht]
  have hsign (b : ℝ) (hb : |b|=1) : MonotoneOn (fun s => K*s^2+b*f s) (Set.Icc (0:ℝ) 1) := by
    have hd (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : HasDerivAt (fun t => K*t^2+b*f t)
        (K*(2*s)+b*(-(s*(A s*Y*Y).trace))) s := by
      simpa using (((hasDerivAt_id s).pow 2).const_mul K).add ((hf s hs).const_mul b)
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem := interior_subset hs
      rw [(hd s hmem).deriv]
      have haux : |b*(s*(A s*Y*Y).trace)|≤s*(2*K) := by
        rw [abs_mul,hb,one_mul,abs_mul,abs_of_nonneg hmem.1]
        exact mul_le_mul_of_nonneg_left (traza_frobenius_dos _ _ (bound s hmem).2) hmem.1
      nlinarith only [(abs_le.mp haux).2]
  have h1 := hsign 1 (by norm_num) (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have h2 := hsign (-1) (by norm_num) (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  simp [f,L] at h1 h2
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

end Erdos725.Articulo1

