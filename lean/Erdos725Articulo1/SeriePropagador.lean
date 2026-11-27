import Erdos725Articulo1.Propagador

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Propagador

noncomputable def radio (γ : ℝ) := (1+γ/4)^2

private theorem datos_radio {γ : ℝ} (h0 : 0<γ) (h1 : γ≤1) :
    0 ≤ radio γ ∧ radio γ ≤ 25/16 ∧ 0 ≤ radio γ*(1-γ) ∧ radio γ*(1-γ) ≤ 1-γ/2 := by
  have ha : 0 ≤ γ/4 := by linarith
  have hq : radio γ ≤ (5/4:ℝ)^2 := by unfold radio; gcongr; linarith
  have hneg : 0 ≤ γ^2*(7+γ) := by positivity
  refine ⟨sq_nonneg _,by nlinarith, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h1),?_⟩
  unfold radio; nlinarith only [hneg]

noncomputable def mayorante {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (a b : Fin n ⊕ Fin n) :=
  radio γ*|simetrico Q a b| + ∑' r : ℕ, (radio γ)^(r+2)*|(simetrico Q^(r+2)) a b|

/-- Cota por entrada de la suma de potencias absolutas [ap_clases.tex:8–14]. -/
theorem mayorante_entrada {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ) (a b : Fin n ⊕ Fin n) :
    Summable (fun r : ℕ => (radio γ)^(r+2)*|(simetrico Q^(r+2)) a b|) ∧
    mayorante Q γ a b ≤ 12*M/(γ*n) := by
  let q := radio γ
  let θ := q*(1-γ)
  obtain ⟨hq0,hq,hθ0,hθ⟩ := datos_radio hγ hg
  have hθ1 : θ<1 := by dsimp [θ,q]; linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : 0 ≤ M/n := div_nonneg (by linarith) hn0.le
  have hh (i : ℕ) : q^(i+2)*|(simetrico Q^(i+2)) a b| ≤ (q^2*(M/n))*θ^i := calc
    _ ≤ q^(i+2)*((M/n)*(1-γ)^i) := mul_le_mul_of_nonneg_left (entrada_potencia hn hQ hM h hg hgap i a b)
      (pow_nonneg hq0 _)
    _ = _ := by dsimp [θ]; rw [pow_add,mul_pow]; ring
  have hsum := (summable_geometric_of_lt_one hθ0 hθ1).mul_left (q^2*(M/n))
  have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hq0 _) (abs_nonneg _)) hh hsum
  refine ⟨hs,?_⟩
  have hinv : (1-θ)⁻¹ ≤ 2/γ := by
    rw [← one_div,div_le_div_iff₀ (sub_pos.mpr hθ1) hγ]
    dsimp [θ,q]; linarith
  have ha := hs.tsum_le_tsum hh hsum
  rw [tsum_mul_left,tsum_geometric_of_lt_one hθ0 hθ1] at ha
  have hq2 : q^2 ≤ (25/16:ℝ)^2 := pow_le_pow_left₀ hq0 hq 2
  have hi0 : 0 ≤ (1-θ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ1).le
  change q*|simetrico Q a b|+_ ≤ _
  calc
    _ ≤ q*(M/n) + q^2*(M/n)*(1-θ)⁻¹ := add_le_add (mul_le_mul_of_nonneg_left
      (primera_entrada hn hQ hM h a b) hq0) ha
    _ ≤ (25/16)*(M/n) + (25/16)^2*(M/n)*(2/γ) := by gcongr
    _ ≤ 12*M/(γ*n) := by
      apply (le_div_iff₀ (mul_pos hγ hn0)).mpr
      field_simp
      nlinarith [mul_nonneg (show 0≤M by linarith) (sub_nonneg.mpr hg)]

/-- Cota por fila después de sumar en el orden de la potencia. -/
theorem mayorante_fila {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ) (a : Fin n ⊕ Fin n) :
    (∑' r : ℕ, (radio γ)^(r+1) * ∑ b, |(simetrico Q^(r+1)) a b|) ≤ 7*Real.sqrt M/γ := by
  let q := radio γ
  let θ := q*(1-γ)
  obtain ⟨hq0,hq,hθ0,hθ⟩ := datos_radio hγ hg
  have hθ1 : θ<1 := by dsimp [θ,q]; linarith
  have hh (i : ℕ) : q^(i+1)*(∑ b, |(simetrico Q^(i+1)) a b|) ≤ (2*Real.sqrt M*q)*θ^i := calc
    _ ≤ q^(i+1)*(2*Real.sqrt M*(1-γ)^i) := mul_le_mul_of_nonneg_left
      (suma_potencia hn hQ hM h hg hgap i a) (pow_nonneg hq0 _)
    _ = _ := by dsimp [θ]; rw [pow_succ,mul_pow]; ring
  have hsum := (summable_geometric_of_lt_one hθ0 hθ1).mul_left (2*Real.sqrt M*q)
  have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hq0 _) (sum_nonneg fun _ _ => abs_nonneg _)) hh hsum
  have hle := hs.tsum_le_tsum hh hsum
  rw [tsum_mul_left,tsum_geometric_of_lt_one hθ0 hθ1] at hle
  apply hle.trans
  have hi0 : 0 ≤ (1-radio γ*(1-γ))⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ1).le
  have hi : (1-θ)⁻¹ ≤ 2/γ := by
    rw [← one_div,div_le_div_iff₀ (sub_pos.mpr hθ1) hγ]; dsimp [θ,q]; linarith
  calc
    _ ≤ (2*Real.sqrt M*(25/16))*(2/γ) := by gcongr
    _ ≤ _ := by apply (le_div_iff₀ hγ).mpr; field_simp; linarith [Real.sqrt_nonneg M]

/-- Total de una fila del mismo mayorante que domina cada entrada compleja. -/
theorem suma_mayorante {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ) (a : Fin n ⊕ Fin n) :
    ∑ b, mayorante Q γ a b ≤ 7*Real.sqrt M/γ := by
  let w (r : ℕ) (b : Fin n ⊕ Fin n) := (radio γ)^(r+1)*|(simetrico Q^(r+1)) a b|
  have hs (b : Fin n ⊕ Fin n) : Summable (fun r : ℕ => w r b) :=
    (summable_nat_add_iff 1).mp (mayorante_entrada hn hQ hM hγ h hg hgap a b).1
  have he (b : Fin n ⊕ Fin n) : mayorante Q γ a b = ∑' r : ℕ, w r b := by
    rw [(hs b).tsum_eq_zero_add]; simp [w,mayorante]
  simp_rw [he]
  rw [← Summable.tsum_finsetSum (fun b _ => hs b)]
  simpa only [w,Finset.mul_sum] using mayorante_fila hn hQ hM hγ h hg hgap a

end Erdos725.Articulo1.Propagador
