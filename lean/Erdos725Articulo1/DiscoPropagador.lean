import Erdos725Articulo1.SeriePropagador

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Propagador

/-- Identidad de la serie geométrica a partir de convergencia entrada por entrada. -/
theorem inversa_serie {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : ∀ i j, Summable (fun r : ℕ => (A^r) i j)) :
    ∀ i j, (A*(1-A)⁻¹) i j = ∑' r : ℕ, (A^(r+1)) i j := by
  let T : Matrix ι ι ℂ := Matrix.of (fun i j => ∑' r : ℕ, (A^r) i j)
  have hmul (i j : ι) : (A*T) i j = ∑' r : ℕ, (A^(r+1)) i j := by
    rw [Matrix.mul_apply]
    change (∑ u, A i u * ∑' r : ℕ, (A^r) u j) = _
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun u _ => (h u j).mul_left (A i u))]
    exact tsum_congr fun r => by rw [pow_succ']; rfl
  have hid : (1-A)*T = 1 := by
    rw [sub_mul,one_mul]; ext i j
    rw [Matrix.sub_apply,hmul]
    change (∑' r : ℕ, (A^r) i j) - _ = _
    rw [(h i j).tsum_eq_zero_add,pow_zero,add_sub_cancel_right]
  rw [Matrix.inv_eq_right_inv hid]
  exact hmul

set_option maxHeartbeats 1100000 in
/-- En el disco cerrado de A.1 el núcleo canónico es la suma de potencias y obedece al mismo mayorante. -/
theorem nucleo_complejo {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ)
    {z : ℂ} (hz : ‖z‖≤radio γ) (a b : Fin n ⊕ Fin n) :
    let P := z • (simetrico Q).map Complex.ofRealHom
    let A := -P
    Summable (fun r : ℕ => (A^(r+1)) a b) ∧
    (P*(1+P)⁻¹) a b = -(∑' r : ℕ, (A^(r+1)) a b) ∧ ‖(P*(1+P)⁻¹) a b‖ ≤ mayorante Q γ a b := by
  let J := (simetrico Q).map Complex.ofRealHom
  let P := z • J
  let A := -P
  have powC (r : ℕ) (i j : Fin n ⊕ Fin n) :
      ‖(A^r) i j‖ = ‖z‖^r*|(simetrico Q^r) i j| := by
    have hA : A=(-z) • J := (neg_smul z J).symm
    rw [hA,smul_pow,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,norm_neg]
    simp [J,← Matrix.map_pow,Real.norm_eq_abs]
  let w (r : ℕ) (i j : Fin n ⊕ Fin n) := (radio γ)^r*|(simetrico Q^r) i j|
  have hle (r : ℕ) (i j : Fin n ⊕ Fin n) : ‖(A^r) i j‖ ≤ w r i j := by
    rw [powC]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz r) (abs_nonneg _)
  have hs (i j : Fin n ⊕ Fin n) : Summable (fun r : ℕ => w r i j) := (summable_nat_add_iff 2).mp
    (mayorante_entrada hn hQ hM hγ h hg hgap i j).1
  have hA (i j : Fin n ⊕ Fin n) : Summable (fun r : ℕ => (A^r) i j) :=
    (hs i j).of_norm_bounded (fun r => hle r i j)
  have he := inversa_serie A hA a b
  have hd : 1-A=1+P := sub_neg_eq_add _ _
  have hP : P= -A := (neg_neg P).symm
  have hres : (P*(1+P)⁻¹) a b = -(∑' r : ℕ, (A^(r+1)) a b) := by
    rw [← he,hd]
    calc
      _ = (-A*(1+P)⁻¹) a b := congrArg (fun X => (X*(1+P)⁻¹) a b) hP
      _ = _ := by rw [neg_mul]; rfl
  refine ⟨(summable_nat_add_iff 1).mpr (hA a b),hres,?_⟩
  change ‖(P*(1+P)⁻¹) a b‖ ≤ _
  rw [hres,norm_neg]
  have hw := (summable_nat_add_iff 1).mpr (hs a b)
  have hns := Summable.of_nonneg_of_le (fun r : ℕ => norm_nonneg ((A^(r+1)) a b))
    (fun r => hle (r+1) a b) hw
  apply (norm_tsum_le_tsum_norm hns).trans
  apply (hns.tsum_le_tsum (fun r => hle (r+1) a b) hw).trans_eq
  rw [hw.tsum_eq_zero_add]
  change w 1 a b + _ = _
  simp only [w,pow_one,mayorante]

end Erdos725.Articulo1.Propagador
