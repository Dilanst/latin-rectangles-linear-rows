import Erdos725Articulo1.DeltaExacta

open Finset Matrix
namespace Erdos725.Articulo1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem energia_inversa (A : Matrix ι ι ℝ) (hA : IsUnit A.det) {γ T : ℝ} (hg : 0<γ)
    (hgap : ∀ z, γ*(∑ i, z i^2) ≤ formaLineas A z) (u w : ι → ℝ)
    (hu : ∑ i, u i^2 ≤ T) (hw : ∑ i, w i^2 ≤ T) :
    |u ⬝ᵥ (A⁻¹ *ᵥ w)| ≤ T/γ := by
  let v := A⁻¹ *ᵥ w
  have hev : A *ᵥ v=w := by rw [show v=A⁻¹ *ᵥ w from rfl,mulVec_mulVec,mul_nonsing_inv _ hA,one_mulVec]
  have he : formaLineas A v = v ⬝ᵥ w := by
    conv_rhs => rw [← hev]
    simp only [formaLineas,dotProduct,mulVec,mul_sum,mul_assoc]
  have hvg := hgap v
  rw [he] at hvg
  have hp : 2*γ*(v ⬝ᵥ w) ≤ γ^2*∑ i, v i^2 + ∑ i, w i^2 := by
    simp only [dotProduct,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (γ*v i-w i)]
  have hV : γ^2*∑ i, v i^2 ≤ T := by
    nlinarith only [mul_le_mul_of_nonneg_left hvg hg.le,hp,hw]
  have hh (sign : ℝ) (hs : sign^2=1) : 2*γ*(sign*(u ⬝ᵥ v)) ≤ (∑ i, u i^2)+γ^2*∑ i, v i^2 := by
    simp only [dotProduct,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (u i-sign*γ*v i),show (sign*γ*v i)^2=(γ*v i)^2 by rw [mul_pow,mul_pow,hs]; ring]
  have hplus := hh 1 (by norm_num)
  have hminus := hh (-1) (by norm_num)
  change |u ⬝ᵥ v| ≤ T/γ
  rw [abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ hg]
    linarith only [hminus,hV,hu]
  · rw [le_div_iff₀ hg]
    linarith only [hplus,hV,hu]

/-- Estimación por entradas para la inversa de un operador con diagonal dominante en masa
y brecha euclídea. La constante es uniforme en el número de índices. -/
theorem entrada_green_diagonal (A W : Matrix ι ι ℝ) (m : ι → ℝ)
    (hdec : A=diagonal m+W) (hA : IsUnit A.det) {γ t : ℝ} (hg : 0<γ)
    (hgap : ∀ z, γ*(∑ i, z i^2) ≤ formaLineas A z)
    (hm : ∀ i : ι, (1:ℝ) ≤ m i) (hw : ∀ i j : ι, |W i j|≤t) (i j : ι) :
    |A⁻¹ i j-(1 : Matrix ι ι ℝ) i j/m i| ≤ t+Fintype.card ι*t^2/γ := by
  let D := diagonal m
  have hd : D=A-W := by rw [hdec,add_sub_cancel_right]
  have hId : D*A⁻¹*D=D-W+W*A⁻¹*W := by
    rw [hd,sub_mul,mul_nonsing_inv _ hA,mul_sub,sub_mul,sub_mul,one_mul,one_mul,Matrix.mul_assoc,
      nonsing_inv_mul _ hA,mul_one]
    abel
  have hsq (v : ι → ℝ) (hv : ∀ a, |v a|≤t) : ∑ a, v a^2 ≤ Fintype.card ι*t^2 := by
    calc
      _ ≤ ∑ _ : ι, t^2 := sum_le_sum fun a _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hv a) 2
      _ = _ := by simp
  have hb := energia_inversa A hA hg hgap (W i) (fun a => W a j) (hsq _ (hw i)) (hsq _ (fun a => hw a j))
  have hz : (W*A⁻¹*W) i j = (W i) ⬝ᵥ (A⁻¹ *ᵥ (fun a => W a j)) := by rw [Matrix.mul_assoc]; rfl
  have hentry := congrFun (congrFun hId i) j
  change (diagonal m*A⁻¹*diagonal m) i j = (diagonal m-W+W*A⁻¹*W) i j at hentry
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.sub_apply,hz] at hentry
  have hdiag : diagonal m i j=(1 : Matrix ι ι ℝ) i j*m j := by
    by_cases he : i=j <;> simp [Matrix.one_apply,he]
  rw [hdiag] at hentry
  have hmi : 0 < m i := by linarith [hm i]
  have hmul : (A⁻¹ i j-(1 : Matrix ι ι ℝ) i j/m i)*(m i*m j) =
      (W i) ⬝ᵥ (A⁻¹ *ᵥ (fun a => W a j))-W i j := by
    field_simp [hmi.ne']
    nlinarith only [hentry]
  have hprod : 1 ≤ m i*m j := one_le_mul_of_one_le_of_one_le (hm _) (hm _)
  calc
    _ ≤ |(A⁻¹ i j-(1 : Matrix ι ι ℝ) i j/m i)*(m i*m j)| := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ m i*m j)]
      exact le_mul_of_one_le_right (abs_nonneg _) hprod
    _ ≤ _ := by
      rw [hmul,add_comm t]
      exact (abs_sub _ _).trans (add_le_add hb (hw i j))

end Erdos725.Articulo1
