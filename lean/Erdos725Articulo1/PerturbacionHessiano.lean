import Erdos725Articulo1.TrazaHessiano
import Erdos725Articulo1.InversaHessiano

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Cota de Schur para matrices reales cuyas filas y columnas tienen masa absoluta acotada. -/
theorem norma_por_filas_columnas {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {C : ℝ} (hC : 0≤C) (hr : ∀ i, ∑ j, |A i j|≤C)
    (hc : ∀ j, ∑ i, |A i j|≤C) : ‖A‖≤C := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  change (∑ i, (∑ j, A i j*x j)^2) ≤ _
  have hrow (i : ι) : (∑ j, A i j*x j)^2 ≤ C*∑ j, |A i j| *(x j)^2 := by
    let a (j : ι) := Real.sqrt |A i j|
    let b (j : ι) := a j*|x j|
    have ha (j : ι) : a j^2=|A i j| := Real.sq_sqrt (abs_nonneg _)
    have hb (j : ι) : b j^2=|A i j| *(x j)^2 := by dsimp only [b]; rw [mul_pow,ha,sq_abs]
    have hab (j : ι) : a j*b j=|A i j*x j| := by dsimp only [b]; rw [← mul_assoc,← sq,ha,abs_mul]
    have hcs := sum_mul_sq_le_sq_mul_sq univ a b
    simp only [ha,hb,hab] at hcs
    have hs := abs_sum_le_sum_abs (fun j => A i j*x j) univ
    have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hs2
    exact (hs2.trans hcs).trans (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun j _ => by positivity))
  calc
    _ ≤ ∑ i, C*∑ j, |A i j| *(x j)^2 := sum_le_sum fun i _ => hrow i
    _ = C*∑ j, (∑ i, |A i j|)*(x j)^2 := by rw [← mul_sum,sum_comm]; simp_rw [sum_mul]
    _ ≤ C*∑ j, C*(x j)^2 := mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) hC
    _ = _ := by rw [← mul_sum]; ring

noncomputable def cambioHessiano {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.diagonal (fun i => ∑ j, masaBloque d i j)+masaBloque d

theorem cambio_hessiano_resta {n : ℕ} (D T : Matrix (Fin n) (Fin n) ℝ) :
    hessianoAjustado T-hessianoAjustado D=cambioHessiano (T-D) := by
  have hb : masaBloque (T-D)=masaBloque T-masaBloque D := by
    ext i j
    cases i <;> cases j <;> simp [masaBloque]
  simp only [hessianoAjustado,cambioHessiano,hb,Matrix.sub_apply,sum_sub_distrib]
  have he : diagonal (fun i => (∑ j, masaBloque T i j)-∑ j, masaBloque D i j)=
      diagonal (fun i => ∑ j, masaBloque T i j)-diagonal (fun i => ∑ j, masaBloque D i j) := by
    ext i j; by_cases h : i=j <;> simp [h]
  rw [he]
  abel

theorem datos_cambio_hessiano {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) {v : ℝ} (hv : 0≤v)
    (hd : ∀ i j, |d i j|≤v) :
    (∀ i j, i≠j → |cambioHessiano d i j|≤v) ∧
    (∀ i, ∑ j, |cambioHessiano d i j|≤2*n*v) ∧
    (∀ j, ∑ i, |cambioHessiano d i j|≤2*n*v) ∧ ‖cambioHessiano d‖≤2*n*v := by
  let E := cambioHessiano d
  let B := masaBloque d
  have hs : Eᵀ=E := by
    have hb : Bᵀ=B := by ext i j; cases i <;> cases j <;> rfl
    change (diagonal _+B)ᵀ=diagonal _+B
    rw [transpose_add,diagonal_transpose,hb]
  have ho (i j : Fin n ⊕ Fin n) (hne : i≠j) : |E i j|≤v := by
    simp only [E,cambioHessiano,Matrix.add_apply,diagonal_apply,if_neg hne,zero_add]
    cases i <;> cases j <;> first | exact hd _ _ | simpa [masaBloque] using hv
  have hm (i : Fin n ⊕ Fin n) : ∑ j, |B i j|≤n*v := by
    cases i with
    | inl i => simpa [B,masaBloque,Fintype.sum_sum_type] using sum_le_sum (s:=univ) (fun j _ => hd i j)
    | inr i => simpa [B,masaBloque,Fintype.sum_sum_type] using sum_le_sum (s:=univ) (fun j _ => hd j i)
  have hr (i : Fin n ⊕ Fin n) : ∑ j, |E i j|≤2*n*v := by
    calc
      _ ≤ ∑ j, (|diagonal (fun u => ∑ t, B u t) i j|+|B i j|) := sum_le_sum fun j _ => abs_add_le _ _
      _ = |∑ t, B i t|+∑ j, |B i j| := by simp [sum_add_distrib,diagonal_apply,apply_ite abs]
      _ ≤ _ := by linarith [abs_sum_le_sum_abs (fun t => B i t) univ,hm i]
  have hc (j : Fin n ⊕ Fin n) : ∑ i, |E i j|≤2*n*v := by
    have he (i : Fin n ⊕ Fin n) : E i j=E j i := congrArg (fun A : Matrix _ _ ℝ => A j i) hs
    simpa only [he] using hr j
  exact ⟨ho,hr,hc,norma_por_filas_columnas E (by positivity) hr hc⟩

end Erdos725.Articulo1

