import Erdos725Articulo1.PerturbacionHessiano

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

private theorem suma_fila_producto {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) {S : ℝ}
    (hB : ∀ i, ∑ j, |B i j|≤S) (i : ι) :
    ∑ j, |(A*B) i j|≤(∑ j, |A i j|)*S := by
  calc
    _ ≤ ∑ j, ∑ l, |A i l| * |B l j| := sum_le_sum fun j _ => by
      simpa only [Matrix.mul_apply,abs_mul] using abs_sum_le_sum_abs (fun l => A i l*B l j) _
    _ = ∑ l, |A i l| * (∑ j, |B l j|) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hB l) (abs_nonneg _)

/-- Si el producto del hessiano nuevo por una aproximación tiene defecto de orden dos en
cada entrada, la inversa exacta conserva esa precisión. -/
theorem green_desde_defecto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A V : Matrix ι ι ℝ) {H u : ℝ} (hV : ∀ i, ∑ j, |V i j|≤H)
    (hdef : ∀ i j, |(1-A*V) i j|≤u) (hsmall : (Fintype.card ι:ℝ)*u≤1/2) :
    IsUnit A.det ∧ (∀ i, ∑ j, |A⁻¹ i j|≤2*H) ∧ (∀ i j, |A⁻¹ i j-V i j|≤2*H*u) := by
  let R := 1-A*V
  have hrow (i : ι) : ∑ j, |R i j|≤1/2 := calc
    _ ≤ ∑ _ : ι, u := sum_le_sum fun j _ => hdef i j
    _ ≤ _ := by simpa using hsmall
  have hcol (j : ι) : ∑ i, |R i j|≤1/2 := calc
    _ ≤ ∑ _ : ι, u := sum_le_sum fun i _ => hdef i j
    _ ≤ _ := by simpa using hsmall
  have hnorm := norma_por_filas_columnas R (by norm_num : (0:ℝ)≤1/2) hrow hcol
  have hunit : IsUnit (1-R) := (Units.oneSub R (by linarith)).isUnit
  have ha : IsUnit A.det := by
    have hh := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [show 1-R=A*V by dsimp [R]; abel,det_mul] at hh
    exact isUnit_of_mul_isUnit_left hh
  have he : A⁻¹-V=A⁻¹*R := by
    dsimp [R]
    rw [mul_sub,mul_one,← Matrix.mul_assoc,nonsing_inv_mul _ ha,one_mul]
  have hrowG (i : ι) : ∑ j, |A⁻¹ i j|≤2*H := by
    have hh : ∑ j, |A⁻¹ i j| ≤ (∑ j, |V i j|)+(∑ j, |(A⁻¹*R) i j|) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have hj := congrFun (congrFun he i) j
      simp only [Matrix.sub_apply] at hj
      rw [← hj,add_comm]
      simpa only [sub_add_cancel] using (abs_add_le (A⁻¹ i j-V i j) (V i j))
    linarith only [hh,suma_fila_producto A⁻¹ R hrow i,hV i]
  refine ⟨ha,hrowG,?_⟩
  intro i j
  have hu : 0≤u := (abs_nonneg _).trans (hdef i j)
  change |(A⁻¹-V) i j|≤_
  rw [he,Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l, |A⁻¹ i l| * u := sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdef l j) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrowG i) hu

/-- Defecto puntual de la restricción de Green al omitir un número finito de índices. -/
theorem defecto_green_retenido {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι ↪ κ) (A G : Matrix κ κ ℝ) (J : Matrix ι ι ℝ) (hAG : A*G=1)
    {b c d H : ℝ} (hJ : ∀ i j, |J i j-A (f i) (f j)|≤d)
    (ha : ∀ i l, l∉univ.map f → |A (f i) l|≤b)
    (hg : ∀ l j, l∉univ.map f → |G l (f j)|≤c) (hcol : ∀ j, ∑ i, |G i j|≤H)
    (i j : ι) : |(1-J*G.submatrix f f) i j|≤((univ.map f)ᶜ.card:ℝ)*(b*c)+d*H := by
  let S := univ.map f
  have h1 : (1 : Matrix κ κ ℝ) (f i) (f j) = (1 : Matrix ι ι ℝ) i j := by simp [one_apply,f.injective.eq_iff]
  have hsplit := sum_add_sum_compl S (fun l => A (f i) l*G l (f j))
  have hsum : ∑ l ∈ S, A (f i) l*G l (f j)=∑ l, A (f i) (f l)*G (f l) (f j) := by simp [S]
  rw [hsum,← Matrix.mul_apply,hAG,h1] at hsplit
  have he : (1-J*G.submatrix f f) i j =
      (∑ l ∈ Sᶜ, A (f i) l*G l (f j)) - ∑ l, (J i l-A (f i) (f l))*G (f l) (f j) := by
    simp only [Matrix.sub_apply,Matrix.mul_apply,submatrix_apply,sub_mul,sum_sub_distrib]
    linarith only [hsplit]
  have hd : 0≤d := (abs_nonneg _).trans (hJ i j)
  rw [he]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _l ∈ Sᶜ, b*c := sum_le_sum fun l hl => by
        rw [abs_mul]
        exact mul_le_mul (ha i l (mem_compl.mp hl)) (hg l j (mem_compl.mp hl)) (abs_nonneg _)
          ((abs_nonneg _).trans (ha i l (mem_compl.mp hl)))
      _ = _ := by simp [S]
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ l, d*|G (f l) (f j)| := sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hJ _ _) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ hd
        have hh := sum_le_univ_sum_of_nonneg (s:=S) (fun l => abs_nonneg (G l (f j)))
        simpa [S] using hh.trans (hcol (f j))

end Erdos725.Articulo1
