import Erdos725Articulo1.GreenSchurTorre
import Erdos725Articulo1.HessianoRetenido

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

theorem norma_inversa_de_energia {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) {γ : ℝ} (hg : 0<γ)
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas A z) : ‖A⁻¹‖≤1/γ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let v := A⁻¹ *ᵥ x.ofLp
  have he : A *ᵥ v=x.ofLp := by dsimp only [v]; rw [mulVec_mulVec,mul_nonsing_inv _ hA,one_mulVec]
  have hform : formaLineas A v=v ⬝ᵥ x.ofLp := by
    conv_rhs => rw [← he]
    simp only [formaLineas,dotProduct,mulVec,mul_sum,mul_assoc]
  have hh := hgap v
  rw [hform] at hh
  have hp : 2*γ*(v ⬝ᵥ x.ofLp)≤γ^2*(∑ i, v i^2)+∑ i,(x i)^2 := by
    simp only [dotProduct,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (γ*v i-x i)]
  have hs : γ^2*(∑ i, v i^2)≤∑ i, (x i)^2 := by nlinarith only [hp,mul_le_mul_of_nonneg_left hh hg.le]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  change (∑ i,v i^2)≤(1/γ)^2*(∑ i,(x i)^2)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hg),mul_comm]
  exact hs

private theorem norma_submatriz_inyectiva {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) (i : ι → κ) (hi : Function.Injective i) :
    ‖A.submatrix i i‖≤‖A‖ := by
  let E : Matrix κ ι ℝ := Matrix.of fun a k => if a=i k then 1 else 0
  have hE : Eᵀ*E=1 := by ext a b; simp [E,mul_apply,one_apply,hi.eq_iff,eq_comm]
  have h : ‖E‖=1 := by
    have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self E
    rw [conjTranspose_eq_transpose_of_trivial,hE,norm_one] at h₁
    nlinarith [norm_nonneg E]
  have ht : ‖Eᵀ‖=1 := by simpa [conjTranspose_eq_transpose_of_trivial,h] using Matrix.l2_opNorm_conjTranspose E
  have heq : A.submatrix i i=Eᵀ*A*E := by ext a b; simp [E,mul_apply,ite_mul,mul_ite]
  rw [heq]
  calc
    _ ≤ ‖Eᵀ*A‖*‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Eᵀ‖*‖A‖)*‖E‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [h,ht,one_mul,mul_one]

/-- Cota espectral del inverso de Schur en el subespacio ortogonal a la dirección
nula. Se obtiene directamente de la brecha del hessiano padre [parte_03.tex:65–80]. -/
theorem norma_green_schur {n : ℕ} (hn : 0<n) (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1))
    (hA : IsUnit (bloqueMarcado D r c).det) {γ : ℝ} (hg : 0<γ)
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado D) z) : ‖inversaSchur D r c‖≤1/γ := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let Q := mediaSignada n
  let Z := 1-Q
  let i := indiceRetenido r c
  let G := (hessianoAjustado D)⁻¹
  let V := G.submatrix i i
  have hG := isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha D hg hgap).ne'
  have hin : Function.Injective i := by rintro (a|a) (b|b) <;> simp [i,indiceRetenido]
  have hV : ‖V‖≤1/γ := (norma_submatriz_inyectiva G i hin).trans (norma_inversa_de_energia _ hG hg hgap)
  obtain ⟨hqq,hqt⟩ := proyector_modo_signado hn
  have hZZ : Zᵀ*Z=Z := by
    change (1-Q)ᵀ*(1-Q)=1-Q
    rw [transpose_sub,transpose_one,hqt,mul_sub,mul_one,sub_mul,one_mul,hqq,sub_self,sub_zero]
  have hZ : ‖Z‖≤1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Z
    rw [conjTranspose_eq_transpose_of_trivial,hZZ] at h
    by_contra! hh
    nlinarith only [h,mul_pos (lt_trans zero_lt_one hh) (sub_pos.mpr hh)]
  rw [green_schur_comprimido hn D r c hA hG]
  change ‖Z*V*Z‖≤_
  calc
    _ ≤ ‖Z*V‖*‖Z‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Z‖*‖V‖)*‖Z‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1*(1/γ))*1 := mul_le_mul (mul_le_mul hZ hV (norm_nonneg _) (by norm_num)) hZ (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Erdos725.Articulo1

