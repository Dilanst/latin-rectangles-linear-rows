import Erdos725Articulo1.NormaBloque

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Propagador

/-- Bloque simétrico de la matriz centrada en la clase de (L*) [ap_clases.tex:2–14]. -/
noncomputable def simetrico {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.fromBlocks 0 (Q-U n) (Q-U n)ᵀ 0

theorem fila_centrada {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (h : ∀ i j, Q i j ≤ M/n) (i : Fin n) :
    ∑ j, (Q i j - 1/(n:ℝ))^2 ≤ M/n := by
  obtain ⟨hp,hf,_⟩ := mem_doublyStochastic_iff_sum.mp hQ
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have he (j : Fin n) : (Q i j-1/(n:ℝ))^2 = (Q i j)^2 - (2/n)*Q i j + (1/(n:ℝ))^2 := by ring
  have hs : ∑ j, (Q i j)^2 ≤ M/n := calc
    _ ≤ ∑ j, (M/n)*Q i j := by
      exact sum_le_sum fun j _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (h i j) (hp i j)
    _ = _ := by rw [← mul_sum,hf i,mul_one]
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hf i,mul_one,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have heq : (n:ℝ)*(1/(n:ℝ))^2 = 1/n := by field_simp
  rw [heq]
  rw [show (2:ℝ)/n = 2*(1/(n:ℝ)) by ring]
  linarith [show (0:ℝ)≤1/n by positivity]

theorem filas_bloque {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (h : ∀ i j, Q i j ≤ M/n)
    (a : Fin n ⊕ Fin n) : ∑ j, (simetrico Q a j)^2 ≤ M/n := by
  have hT : Qᵀ ∈ doublyStochastic ℝ (Fin n) := by
    obtain ⟨hp,hf,hc⟩ := mem_doublyStochastic_iff_sum.mp hQ
    exact mem_doublyStochastic_iff_sum.mpr ⟨fun i j => hp j i,hc,hf⟩
  cases a with
  | inl a => simpa [Fintype.sum_sum_type,simetrico,U] using fila_centrada hn hQ h a
  | inr a =>
    simpa [Fintype.sum_sum_type,simetrico,U] using fila_centrada hn hT (fun i j => h j i) a

theorem simetria {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : (simetrico Q)ᵀ = simetrico Q := by
  ext a b
  cases a <;> cases b <;> rfl

private theorem norma_cuadrados {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ∑ i, (A *ᵥ v) i ^ 2 ≤ ‖A‖^2 * ∑ i, v i^2 := by
  let x := (EuclideanSpace.equiv ι ℝ).symm v
  have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (Matrix.l2_opNorm_mulVec A x)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hh
  simpa only [Real.norm_eq_abs,sq_abs] using hh

private theorem columna_siguiente {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (j : ι) (r : ℕ) : ∑ i, ((A^(r+1)) i j)^2 ≤ (‖A‖^r)^2 * ∑ i, (A i j)^2 := by
  have he (i : ι) : (A^(r+1)) i j = (A^r *ᵥ (fun i => A i j)) i := by rw [pow_succ]; rfl
  simp only [he]
  apply (norma_cuadrados (A^r) _).trans
  gcongr
  letI : Nonempty ι := ⟨j⟩
  exact norm_pow_le _ _

/-- Cota por entrada de la potencia r+2; la constante de la fuente es 2M. -/
theorem entrada_potencia {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ)
    (r : ℕ) (a b : Fin n ⊕ Fin n) : |(simetrico Q^(r+2)) a b| ≤ (M/n)*(1-γ)^r := by
  let A := simetrico Q
  have hpos : 0 ≤ M/(n:ℝ) := by positivity [show 0≤M by linarith]
  have hrow := filas_bloque hn hQ h a
  have hcol : (∑ i, (A i b)^2) ≤ M/n := by
    have he (i) : A i b = A b i := congrArg (fun B : Matrix _ _ ℝ => B b i) (simetria Q)
    simp_rw [he]; exact filas_bloque hn hQ h b
  have hnorm : ‖A‖ ≤ 1-γ := (norma_bloque_simetrico _).trans hgap
  have hC : (∑ i, ((A^(r+1)) i b)^2) ≤ ((1-γ)^r)^2*(M/n) := by
    apply (columna_siguiente A b r).trans
    apply mul_le_mul _ hcol (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg A) _) (pow_le_pow_left₀ (norm_nonneg A) hnorm _) _
  have hx : (A^(r+2)) a b = ∑ i, A a i * (A^(r+1)) i b := by rw [pow_succ']; rfl
  change |(A^(r+2)) a b| ≤ _
  rw [hx]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hpos (pow_nonneg (sub_nonneg.mpr hg) _))).mp
  rw [sq_abs]
  calc
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (M/n)*(((1-γ)^r)^2*(M/n)) :=
      mul_le_mul hrow hC (sum_nonneg fun _ _ => sq_nonneg _) hpos
    _ = _ := by ring

theorem primera_entrada {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M)
    (h : ∀ i j, Q i j ≤ M/n) (a b : Fin n ⊕ Fin n) :
    |simetrico Q a b| ≤ M/n := by
  have hp := (mem_doublyStochastic_iff_sum.mp hQ).1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : (1:ℝ)/n ≤ M/n := div_le_div_of_nonneg_right hM hn0.le
  have hk (i j : Fin n) : |Q i j - 1/(n:ℝ)| ≤ M/n := by
    exact abs_le.mpr ⟨by linarith [hp i j],by linarith [h i j,show (0:ℝ)≤1/n by positivity]⟩
  cases a <;> cases b <;> first
    | exact hk _ _
    | exact le_trans (by norm_num [simetrico]) (div_nonneg (show 0≤M by linarith) hn0.le)

/-- Suma de las entradas absolutas de una potencia, por su segundo momento euclídeo. -/
theorem suma_potencia {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ)
    (r : ℕ) (a : Fin n ⊕ Fin n) : ∑ b, |(simetrico Q^(r+1)) a b| ≤ 2*Real.sqrt M*(1-γ)^r := by
  let A := simetrico Q
  let ι := Fin n ⊕ Fin n
  have hpos : 0 ≤ M/(n:ℝ) := by positivity [show 0≤M by linarith]
  have hnorm : ‖A‖ ≤ 1-γ := (norma_bloque_simetrico _).trans hgap
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs (r : ℕ) (a b : ι) : (A^r) a b = (A^r) b a := by
    have ht : (A^r)ᵀ = A^r := by rw [transpose_pow,show Aᵀ=A from simetria Q]
    exact congrArg (fun T : Matrix ι ι ℝ => T b a) ht
  have hcol : (∑ i, (A i a)^2) ≤ M/n := by
    have he (i) : A i a = A a i := congrArg (fun B : Matrix ι ι ℝ => B a i) (simetria Q)
    simp_rw [he]; exact filas_bloque hn hQ h a
  have hbound := columna_siguiente A a r
  have hb : (∑ i, ((A^(r+1)) i a)^2) ≤ ((1-γ)^r)^2*(M/n) := hbound.trans
    (mul_le_mul (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (pow_le_pow_left₀ (norm_nonneg _) hnorm _) _)
      hcol (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun _ => (1:ℝ)) (fun b => |(A^(r+1)) b a|)
  simp only [ι,one_mul,one_pow,sq_abs,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_add] at hcs
  change (∑ b, |(A^(r+1)) a b|) ≤ _
  simp_rw [hs (r+1) a]
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity [sub_nonneg.mpr hg])).mp
  calc
    _ ≤ _ := hcs
    _ ≤ ((n:ℝ)+n)*(((1-γ)^r)^2*(M/n)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2*M*((1-γ)^r)^2 := by field_simp; ring
    _ ≤ _ := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (show 0≤M by linarith)]
      nlinarith [mul_nonneg (show 0≤M by linarith) (sq_nonneg ((1-γ)^r))]

end Erdos725.Articulo1.Propagador
