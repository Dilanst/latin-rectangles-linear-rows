import Erdos725Articulo1.JacobiReal
import Erdos725Articulo1.PropagadorMenor

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem cuadrados_accion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) : ∑ i, (A *ᵥ v) i^2 ≤ ‖A‖^2*(∑ i, v i^2) := by
  let x := (EuclideanSpace.equiv ι ℝ).symm v
  have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (Matrix.l2_opNorm_mulVec A x)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hh
  simpa only [Real.norm_eq_abs,sq_abs] using hh

/-- Inversa en norma de filas para una perturbación simétrica, usando sólo la cota
entrada a entrada y la brecha espectral. -/
theorem filas_inversa_simetrica {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hs : Aᵀ=A) {a δ : ℝ} (ha : 0≤a) (hδ : 0<δ)
    (he : ∀ i j, |A i j|≤a) (hgap : ‖A‖≤1-δ) :
    let V := (1+A)⁻¹
    IsUnit (1+A).det ∧ Vᵀ=V ∧ ∀ i, ∑ j, |V i j| ≤ 1+(Fintype.card ι)*a/δ := by
  let V := (1+A)⁻¹
  let N : ℝ := Fintype.card ι
  have hh : ‖-A‖<1 := by rw [norm_neg]; linarith
  have hunit : IsUnit (1+A) := by simpa using (show IsUnit (1- -A) from (Units.oneSub (-A) hh).isUnit)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hLV : (1+A)*V=1 := Matrix.mul_nonsing_inv _ hdet
  have hsum : V=∑' r : ℕ, (-A)^r := by
    change (1+A)⁻¹=_
    rw [Matrix.nonsing_inv_eq_ringInverse]; simpa using (geom_series_eq_inverse (-A) hh).symm
  have hv : ‖V‖≤1/δ := by
    rw [hsum]
    have h := tsum_geometric_le_of_norm_lt_one (-A) hh
    rw [norm_neg,norm_one,sub_self,zero_add] at h
    exact h.trans (by rw [one_div]; exact (inv_le_inv₀ (by linarith) hδ).mpr (by linarith))
  have hsym : Vᵀ=V := by change ((1+A)⁻¹)ᵀ=(1+A)⁻¹; rw [Matrix.transpose_nonsing_inv,transpose_add,transpose_one,hs]
  refine ⟨hdet,hsym,?_⟩
  intro i
  have hV : V=1-A*V := by rw [add_mul,one_mul] at hLV; exact eq_sub_of_add_eq hLV
  have hrow : ∑ j, A i j^2≤N*a^2 := calc
    _ ≤ ∑ _j : ι, a^2 := sum_le_sum fun j _ => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
    _ = _ := by simp [N]
  have hAV (j : ι) : (A*V) i j=(V *ᵥ fun u => A i u) j := by
    have hVa (k : ι) : V k j=V j k := congrArg (fun M => M j k) hsym
    simp only [Matrix.mul_apply,mulVec,dotProduct,hVa,mul_comm]
  have hsq : (∑ j, (A*V) i j^2) ≤ (1/δ)^2*(N*a^2) := by
    simp_rw [hAV]
    exact (cuadrados_accion V (A i)).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv _) hrow
      (sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) (fun j => |(A*V) i j|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at hcs
  have hN : 0≤N := Nat.cast_nonneg _
  have hab : ∑ j, |(A*V) i j| ≤ N*a/δ := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
    exact hcs.trans ((mul_le_mul_of_nonneg_left hsq hN).trans_eq (by ring))
  change (∑ j, |V i j|) ≤ 1+N*a/δ
  calc
    _ ≤ ∑ j, (|(1:Matrix ι ι ℝ) i j|+|(A*V) i j|) := by
      apply sum_le_sum
      intro j _
      calc
        |V i j| = |(1:Matrix ι ι ℝ) i j-(A*V) i j| := congrArg (fun M : Matrix ι ι ℝ => |M i j|) hV
        _ ≤ _ := abs_sub _ _
    _ ≤ _ := by simpa [sum_add_distrib,one_apply,apply_ite] using hab

/-- Traza con dos órdenes de perturbación: d en el bloque retenido y a en las líneas suprimidas. -/
theorem traza_cambio_lineas {ι : Type*} [Fintype ι] [DecidableEq ι] (V E : Matrix ι ι ℝ)
    (S : Finset ι) {H a d : ℝ} (ha : 0≤a) (hd : 0≤d) (hV : Vᵀ=V)
    (hv : ∀ i, ∑ j, |V i j| ≤ H) (he : ∀ i j, |E i j|≤a)
    (hf : ∀ i ∉ S, ∀ j ∉ S, |E i j|≤d) :
    |(V*E).trace| ≤ ((Fintype.card ι)*d+2*S.card*a)*H := by
  let r (i : ι) := if i∈S then a else 0
  have hr (i) : 0≤r i := by dsimp [r]; split <;> positivity
  have hrS : ∑ i, r i = S.card*a := by simp [r]
  have hbound (i j : ι) : |E j i|≤d+r i+r j := by
    by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [r,hi,hj]
    all_goals first | exact hf _ hj _ hi | linarith [he j i]
  have hrall : ∑ i, ∑ j, |V i j| ≤ (Fintype.card ι)*H := by simpa using sum_le_sum (s:=univ) (fun i _ => hv i)
  have hcol (j : ι) : ∑ i, |V i j| ≤ H := by
    have hh (i) : V i j = V j i := congrArg (fun A => A j i) hV
    simp_rw [hh]; exact hv j
  have hrowR : ∑ i, ∑ j, |V i j| * r i ≤ S.card*a*H := by
    simp_rw [← sum_mul]
    calc
      _ ≤ ∑ i, H*r i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i) (hr i)
      _ = _ := by rw [← mul_sum,hrS]; ring
  have hcolR : ∑ i, ∑ j, |V i j| * r j ≤ S.card*a*H := by
    rw [sum_comm]
    simp_rw [← sum_mul]
    calc
      _ ≤ ∑ j, H*r j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (hr j)
      _ = _ := by rw [← mul_sum,hrS]; ring
  change |∑ i, ∑ j, V i j*E j i|≤_
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)).trans
  calc
    _ ≤ ∑ i, ∑ j, |V i j| * (d+r i+r j) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound i j) (abs_nonneg _)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib]
      have hconst : (∑ i, ∑ j, |V i j| *d) = (∑ i, ∑ j, |V i j|)*d := by simp_rw [sum_mul]
      rw [hconst]
      nlinarith only [mul_le_mul_of_nonneg_right hrall hd,hrowR,hcolR]

/-- Interpolación entre dos bloques simétricos. La cota depende de cuántas líneas admiten
cambios de orden a y de la variación d en las demás entradas. -/
theorem logdet_por_lineas {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (S : Finset ι) (hsA : Aᵀ=A) (hsB : Bᵀ=B)
    {δ a d : ℝ} (hδ : 0<δ) (ha : 0≤a) (hd : 0≤d)
    (hA : ‖A‖≤1-δ) (hB : ‖B‖≤1-δ) (hAa : ∀ i j, |A i j|≤a) (hBa : ∀ i j, |B i j|≤a)
    (he : ∀ i ∉ S, ∀ j ∉ S, |B i j-A i j|≤d) :
    |Real.log (1+B).det-Real.log (1+A).det| ≤
      ((Fintype.card ι)*d+4*S.card*a)*(1+(Fintype.card ι)*a/δ) := by
  let E := B-A
  let H := 1+(Fintype.card ι)*a/δ
  have hmat (s : ℝ) : (1+A)+s • E=1+((1-s) • A+s • B) := by dsimp [E]; module
  have hfull (i j) : |E i j|≤2*a := (abs_sub _ _).trans (by linarith [hBa i j,hAa i j])
  have hc (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
      let C := (1-s) • A+s • B
      IsUnit (1+C).det ∧ ((1+C)⁻¹)ᵀ=(1+C)⁻¹ ∧ ∀ i, ∑ j, |(1+C)⁻¹ i j|≤H := by
    let C := (1-s) • A+s • B
    have h0 := hs.1
    have h1 := sub_nonneg.mpr hs.2
    apply filas_inversa_simetrica C (by simp [C,hsA,hsB]) ha hδ
    · intro i j
      change |(1-s)*A i j+s*B i j|≤_
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h0]
      linarith only [mul_le_mul_of_nonneg_left (hAa i j) h1,mul_le_mul_of_nonneg_left (hBa i j) h0]
    · change ‖(1-s) • A+s • B‖≤_
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h1,abs_of_nonneg h0]
      linarith only [mul_le_mul_of_nonneg_left hA h1,mul_le_mul_of_nonneg_left hB h0]
  have hh := cambio_logdet_recta (1+A) E
    (fun s hs => by rw [hmat]; exact (hc s hs).1)
    (fun s hs => by
      rw [hmat]
      exact traza_cambio_lineas _ E S (by positivity : 0≤2*a) hd (hc s hs).2.1 (hc s hs).2.2 hfull he)
  have hend : 1+A+E=1+B := by dsimp [E]; abel
  rw [hend] at hh
  exact hh.trans_eq (by dsimp [H]; ring)

end Erdos725.Articulo1

