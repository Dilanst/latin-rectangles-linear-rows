import Erdos725Articulo1.FilaAnalitica
import Erdos725Articulo1.Coeficiente
import Erdos725Articulo1.NormaBloque

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

namespace CoefResidual

variable {n m : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def B (b : Mat n) := bᵀ * b
noncomputable def G (b : Mat n) := (1 - B b)⁻¹
noncomputable def Q (b : Mat n) := b * (B b * G b)
noncomputable def T (b : Mat n) := ((B b)^2 * G b).trace
noncomputable def Tdos (b : Mat n) := ((B b)^2 * (G b)^2).trace
noncomputable def Izq (b : Mat n) := b * G b * bᵀ
noncomputable def Der (b : Mat n) := B b * G b
noncomputable def K (b : Mat n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-(Izq b)) (b * G b) ((b * G b)ᵀ) (-(Der b))
noncomputable def D (b : Mat n) (g : ℝ) (a : Fin n ⊕ Fin n) := -(K b a a) - g/n

noncomputable def SumaCubo {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 3

noncomputable def Rem (b : Mat n) (g : ℝ) : ℝ :=
  -(3/4)*(n : ℝ)*(∑ a, D b g a ^ 2) +
  n/2*(∑ a, ∑ c, D b g a * K b a c * D b g c) -
  n/3*(SumaCubo (Izq b) + SumaCubo (Der b)) +
  2*n*(∑ i, ∑ j, b i j * Q b i j ^ 2) + (2*n/3)*SumaCubo (Q b)

private theorem sim_G (b : Mat n) : (G b)ᵀ = G b := by
  simp [G, B, Matrix.transpose_nonsing_inv]

private theorem resolvente (b : Mat n) (hr : ‖b‖ < 1) :
    G b = 1 + B b * G b ∧ G b = 1 + G b * B b := by
  have hunit : IsUnit (1-B b).det := isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos b hr).ne'
  have h1 := Matrix.mul_nonsing_inv (1-B b) hunit
  have h2 := Matrix.nonsing_inv_mul (1-B b) hunit
  change (1-B b)*G b = 1 at h1
  change G b*(1-B b) = 1 at h2
  rw [sub_mul, one_mul] at h1
  rw [mul_sub, mul_one] at h2
  exact ⟨sub_eq_iff_eq_add.mp h1, sub_eq_iff_eq_add.mp h2⟩

/-- Inversión de la matriz por bloques de la fórmula de Li. -/
theorem forma_bloques (b : Mat n) (hr : ‖b‖ < 1) :
    let B₀ := (Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    B₀ * (1+B₀)⁻¹ = K b := by
  dsimp only
  let X := Matrix.fromBlocks (1 + Izq b) (-(b * G b)) (-(G b * bᵀ)) (G b)
  let B₀ := (Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  have hG := resolvente b hr
  have h1 : 1 + B₀ = Matrix.fromBlocks 1 b bᵀ 1 := by
    change 1 + Matrix.fromBlocks 0 b bᵀ 0 = _
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add]; simp
  have hinv : (1 + B₀) * X = 1 := by
    rw [h1, ← Matrix.fromBlocks_one]
    dsimp only [X]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp [Izq, Matrix.mul_assoc]
    · simp
    · have eq := congrArg (fun M : Mat n => M * bᵀ) hG.1
      change G b * bᵀ = (1 + bᵀ*b*G b)*bᵀ at eq
      simp only [add_mul, one_mul, Matrix.mul_assoc] at eq
      simp only [mul_add, mul_one, mul_neg, one_mul, Izq, Matrix.mul_assoc]
      rw [← eq, add_neg_cancel]
    · have hh := sub_eq_of_eq_add hG.1
      simp only [mul_neg, one_mul, ← Matrix.mul_assoc]
      change -(B b * G b) + G b = 1
      simpa [sub_eq_add_neg, add_comm] using hh
  change B₀ * (1+B₀)⁻¹ = K b
  rw [Matrix.inv_eq_right_inv hinv]
  have hK : B₀ * X = 1 - X := by
    rw [add_mul, one_mul] at hinv
    exact eq_sub_of_add_eq' hinv
  rw [hK]
  ext a c
  cases a <;> cases c <;> simp [K, X, Izq, Der, Matrix.transpose_mul, sim_G, Matrix.one_apply]
  rename_i i j
  have he := congrArg (fun M : Mat n => M i j) hG.1
  change G b i j = (1 + B b * G b) i j at he
  simp only [Matrix.add_apply, Matrix.one_apply] at he
  linarith

private theorem traza_Der (b : Mat n) (hr : ‖b‖ < 1) :
    (Der b).trace = (B b).trace + T b := by
  have he := congrArg (fun M : Mat n => B b * M) (resolvente b hr).1
  change B b * G b = B b * (1 + B b * G b) at he
  rw [mul_add, mul_one, ← Matrix.mul_assoc, ← sq] at he
  simp [Der, T, he, Matrix.trace_add]

private theorem traza_Izq (b : Mat n) : (Izq b).trace = (Der b).trace := by
  unfold Izq Der B
  rw [Matrix.trace_mul_comm (b*G b) bᵀ, ← Matrix.mul_assoc]

private theorem suma_D (b : Mat n) (g : ℝ) (hn : 0 < n) (hr : ‖b‖ < 1) (hg : (B b).trace = g) :
    ∑ a, D b g a = 2*T b := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd := traza_Der b hr
  rw [hg] at hd
  simp only [D, sum_sub_distrib, Fintype.sum_sum_type, K, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, neg_neg,
    sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, nsmul_eq_mul]
  change (Izq b).trace + (Der b).trace - _ = _
  rw [traza_Izq, hd]
  field_simp
  ring

private theorem suma_col_mul (a c : Mat n) (ha : ∀ j, ∑ i, a i j = 0) (j : Fin n) :
    ∑ i, (a*c) i j = 0 := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp [← sum_mul, ha]

private theorem sim_K (b : Mat n) (hr : ‖b‖ < 1) : (K b)ᵀ = K b := by
  have hh := resolvente b hr
  have he : G b * B b = B b * G b := add_left_cancel (hh.2.symm.trans hh.1)
  have hB : (B b)ᵀ = B b := by simp [B, Matrix.transpose_mul]
  simp [K, Izq, Der, Matrix.fromBlocks_transpose, Matrix.transpose_mul, sim_G, hB, he,
    Matrix.mul_assoc]

private theorem suma_K (b : Mat n) (hr : ‖b‖ < 1) (hf : ∀ i, ∑ j, b i j = 0)
    (hc : ∀ j, ∑ i, b i j = 0) (c : Fin n ⊕ Fin n) : ∑ a, K b a c = 0 := by
  have hbt : ∀ j, ∑ i, bᵀ i j = 0 := hf
  have hB : ∀ j, ∑ i, B b i j = 0 := suma_col_mul _ _ hbt
  have hBG := suma_col_mul (B b) (G b) hB
  have hbG := suma_col_mul b (G b) hc
  have hbGT (j : Fin n) : ∑ i, ((b * G b)ᵀ) i j = 0 := by
    rw [Matrix.transpose_mul, sim_G]
    have he := congrArg (fun M : Mat n => M * bᵀ) (resolvente b hr).1
    change G b * bᵀ = (1 + B b * G b) * bᵀ at he
    rw [add_mul, one_mul] at he
    rw [he]
    simp only [Matrix.add_apply, sum_add_distrib, hbt, zero_add]
    exact suma_col_mul _ _ hBG _
  cases c with
  | inl j =>
    simp only [Fintype.sum_sum_type, K, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.neg_apply, sum_neg_distrib, Izq, suma_col_mul _ _ hbG, hbGT, neg_zero, add_zero]
  | inr j =>
    simp only [Fintype.sum_sum_type, K, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.neg_apply, sum_neg_distrib, Der, hBG, hbG, neg_zero, add_zero]

private theorem suma_diag_cuadrado (b : Mat n) (g : ℝ) (hn : 0 < n) (hr : ‖b‖ < 1)
    (hg : (B b).trace = g) :
    (∑ a, K b a a ^ 2) = 2*g^2/n + 4*g*T b/n + ∑ a, D b g a ^ 2 := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (a) : K b a a ^ 2 = ((g/n)^2 + (2*g/n)*D b g a) + D b g a ^ 2 := by
    unfold D; ring
  simp only [he, sum_add_distrib, ← mul_sum, suma_D b g hn hr hg, sum_const, card_univ,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_add, nsmul_eq_mul]
  field_simp
  ring

private theorem suma_diag_mixta (b : Mat n) (g : ℝ) (hr : ‖b‖ < 1)
    (hf : ∀ i, ∑ j, b i j = 0) (hc : ∀ j, ∑ i, b i j = 0) :
    (∑ a, ∑ c, K b a a * K b a c * K b c c) =
      ∑ a, ∑ c, D b g a * K b a c * D b g c := by
  have hcol := suma_K b hr hf hc
  have hrow (a) : ∑ c, K b a c = 0 := by
    have he (c) : K b a c = K b c a := congrArg (fun M : Matrix _ _ ℝ => M c a) (sim_K b hr)
    simp_rw [he]; exact hcol a
  have hab (a c) : K b a a * K b a c * K b c c =
      D b g a * K b a c * D b g c + ((D b g a + g/n)*(g/n)) * K b a c +
        K b a c * ((g/n) * D b g c) := by unfold D; ring
  have hzero : (∑ a, ∑ c, K b a c * ((g/n)*D b g c)) = 0 := by
    rw [sum_comm]; simp [← sum_mul, hcol]
  simp only [hab, sum_add_distrib, ← mul_sum, hrow, mul_zero, add_zero, hzero]

private theorem suma_cubos_K (b : Mat n) :
    SumaCubo (K b) = -(SumaCubo (Izq b) + SumaCubo (Der b)) + 2*SumaCubo (b*G b) := by
  have he : SumaCubo ((b*G b)ᵀ) = SumaCubo (b*G b) := sum_comm
  unfold SumaCubo at he ⊢
  simp only [Fintype.sum_sum_type, K, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
    show ∀ x : ℝ, (-x)^3 = -(x^3) from fun x => by ring,
    sum_neg_distrib, sum_add_distrib, he]
  ring

private theorem suma_cuadrado_Q {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (hm : m < n) :
    (∑ i, ∑ j, Centrada σ i j ^ 2 * Q (Centrada σ) i j) = (Razon m n-1)/n * T (Centrada σ) := by
  let b := Centrada σ
  let g := Razon m n
  have hentry (i j) : b i j ^ 2 = g/(n : ℝ)^2 + ((g-1)/n)*b i j := by
    dsimp only [b, g]
    rw [centrada_entrada hm]
    split <;> ring
  have hz : (∑ i, ∑ j, Q b i j) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j _ => suma_col_mul b _ (centrada_columna_cero hσ hm) j
  have ht : (∑ i, ∑ j, b i j * Q b i j) = T b := by
    rw [sum_comm]
    change (bᵀ * Q b).trace = T b
    simp only [Q, ← Matrix.mul_assoc, T, sq, B]
  change (∑ i, ∑ j, b i j ^ 2 * Q b i j) = _
  simp only [hentry, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hz, ht, mul_zero, zero_add]
  rfl

private theorem suma_cubo_bG {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (hm : m < n) (hr : ‖Centrada σ‖ < 1) :
    let b := Centrada σ
    let g := Razon m n
    SumaCubo (b*G b) = ((m : ℝ)/n)*(g^2-1)/n + 3*((g-1)/n * T b) +
      3*(∑ i, ∑ j, b i j * Q b i j^2) + SumaCubo (Q b) := by
  let b := Centrada σ
  have he := congrArg (fun M : Mat n => b*M) (resolvente b hr).1
  change b * G b = b * (1 + B b * G b) at he
  rw [mul_add, mul_one] at he
  change b * G b = b + Q b at he
  have hx (x y : ℝ) : (x+y)^3 = x^3 + 3*(x^2*y) + 3*(x*y^2) + y^3 := by ring
  dsimp only
  change SumaCubo (b*G b) = _
  rw [he]
  simp only [SumaCubo, Matrix.add_apply, hx, sum_add_distrib, ← mul_sum]
  rw [suma_cubos hσ hm, suma_cuadrado_Q hσ hm]

/-- Lema 3.3, fórmula exacta del coeficiente y los cinco sumandos del resto. -/
theorem coeficiente_exacto {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (hm : m < n) (hr : ‖Centrada σ‖ < 1) :
    let b := Centrada σ
    fe (Normalizada σ) = f0 ((m : ℝ)/n) - (3/2)*T b + Tdos b + T b^2/2 + Rem b (Razon m n) := by
  let b := Centrada σ
  let g := Razon m n
  let B₀ := (Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  let C := B₀*(1+B₀)⁻¹
  have hC : C = K b := forma_bloques b hr
  have hg : (B b).trace = g := traza_gram hσ hm
  have hn := Nat.zero_lt_of_lt hm
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℝ) - m ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hm))
  have hconstant : -(3/2)*g^2 + (2/3)*((m : ℝ)/n)*(g^2-1) + (g+g^2)/2 = f0 ((m : ℝ)/n) := by
    unfold g Razon f0
    field_simp
    ring
  have hmix := suma_diag_mixta b g hr (centrada_fila_cero hσ hm) (centrada_columna_cero hσ hm)
  have hcubo := suma_cubo_bG hσ hm hr
  change SumaCubo (b*G b) = _ at hcubo
  change (n : ℝ) * (-(3/4)*(∑ a, C a a ^ 2) + ∑ a, ∑ c, (C a a * C a c * C c c / 2 + C a c ^ 3 / 3)) +
    ((Der b).trace + 2*Tdos b + (Der b).trace^2)/2 = _
  rw [hC]
  simp only [sum_add_distrib, ← sum_div]
  rw [suma_diag_cuadrado b g hn hr hg, hmix, traza_Der b hr, hg]
  have hcubK : (∑ a, ∑ c, K b a c ^ 3) = SumaCubo (K b) := rfl
  rw [hcubK, suma_cubos_K, hcubo, ← hconstant]
  unfold Rem
  change _ = _ - (3/2)*T b + Tdos b + T b^2/2 + _
  dsimp only [g, b]
  field_simp
  ring

noncomputable def Gamma (b : Mat n) := (1 - ‖b‖^2)⁻¹
noncomputable def Eps (b : Mat n) := ((B b)^2).trace

noncomputable def ConstanteRem (b : Mat n) (g δ : ℝ) : ℝ :=
  (3/2 + ‖b‖/(1-‖b‖)) * Gamma b ^ 2 * n * δ + 2/3 * Gamma b ^3 * g +
    2 * max 1 g * ‖b‖^2 * Gamma b ^2 + 2/3 * Gamma b ^3 * ‖b‖^2 * Real.sqrt (g*n*δ)

noncomputable def Constante3 (b : Mat n) (g δ : ℝ) : ℝ :=
  3/2 * Gamma b + Gamma b ^2 * (1 + ‖b‖^2*g/2) + ConstanteRem b g δ

theorem gamma_pos (b : Mat n) (hr : ‖b‖ < 1) : 0 < Gamma b := by
  apply inv_pos.mpr
  have hh := mul_pos (sub_pos.mpr hr) (by positivity : 0 < 1 + ‖b‖)
  nlinarith

private theorem norm_trans (b : Mat n) : ‖bᵀ‖ = ‖b‖ := Matrix.l2_opNorm_conjTranspose b

private theorem der_simm (b : Mat n) (hr : ‖b‖ < 1) : (Der b)ᵀ = Der b := by
  have hh := resolvente b hr
  have he : G b * B b = B b * G b := add_left_cancel (hh.2.symm.trans hh.1)
  simpa only [Der, Matrix.transpose_mul, sim_G, show (B b)ᵀ = B b by simp [B]] using he

private theorem G_intertwine (b : Mat n) (hr : ‖b‖ < 1) : G bᵀ * b = b * G b := by
  have hunit : IsUnit (1 - B bᵀ).det :=
    isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos bᵀ ((norm_trans b).trans_lt hr)).ne'
  have hG := (resolvente b hr).1
  have he : (1 - B bᵀ) * (b * G b) = b := by
    have hx := congrArg (fun M : Mat n => b*M) hG
    change b*G b = b*(1+B b*G b) at hx
    rw [mul_add, mul_one] at hx
    simp only [sub_mul, one_mul, B, transpose_transpose, Matrix.mul_assoc] at hx ⊢
    exact sub_eq_of_eq_add hx
  have hu := congrArg (fun M : Mat n => G bᵀ * M) he
  change G bᵀ * ((1 - B bᵀ)*(b*G b)) = _ at hu
  rw [← Matrix.mul_assoc, show G bᵀ * (1-B bᵀ) = 1 from Matrix.nonsing_inv_mul _ hunit, one_mul] at hu
  exact hu.symm

private theorem izq_trans (b : Mat n) (hr : ‖b‖ < 1) : Izq b = Der bᵀ := by
  have hh := resolvente bᵀ ((norm_trans b).trans_lt hr)
  have he : G bᵀ * B bᵀ = B bᵀ * G bᵀ := add_left_cancel (hh.2.symm.trans hh.1)
  unfold Izq
  rw [← G_intertwine b hr, Matrix.mul_assoc]
  simpa only [B, transpose_transpose, Der] using he

private theorem frob_traza (a : Mat n) : (∑ i, ∑ j, a i j ^ 2) = (aᵀ*a).trace := by
  rw [sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private theorem mixtos (b : Mat n) (hr : ‖b‖ < 1) :
    (Der b)ᵀ * Der b = (B b)^2 * (G b)^2 ∧
    (Q b)ᵀ * Q b = (B b)^3 * (G b)^2 := by
  have hh := resolvente b hr
  have he : G b * B b = B b * G b := add_left_cancel (hh.2.symm.trans hh.1)
  have swap (c : Mat n) : G b * (B b * c) = B b * (G b * c) := by
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc]
  have hq : Q b = b * Der b := rfl
  rw [hq, Matrix.transpose_mul, der_simm b hr]
  rw [Matrix.mul_assoc (Der b) bᵀ, ← Matrix.mul_assoc bᵀ b (Der b)]
  change _ ∧ Der b * (B b * Der b) = _
  simp only [Der, pow_succ, pow_zero, one_mul, Matrix.mul_assoc, swap, and_self]

private theorem eps_trans (b : Mat n) : Eps bᵀ = Eps b := by
  simp only [Eps, B, transpose_transpose, sq]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm b]
  simp [Matrix.mul_assoc]

private theorem traza_cubo_le (b : Mat n) (hr : ‖b‖ < 1) :
    ((B b)^3).trace ≤ ‖b‖^2 * Eps b := by
  let H := (gram_semidefinida b).isHermitian
  have hlt (i) : H.eigenvalues i < 1 := (espectro_gram b i).2.trans_lt (by
    nlinarith [mul_pos (sub_pos.mpr hr) (by positivity : 0 < 1+‖b‖)])
  have ht (p : ℕ) : ((B b)^p).trace = ∑ i, H.eigenvalues i^p := by
    simpa only [pow_zero, one_mul, mul_one] using traza_potencias_resolvente H hlt p 0
  rw [ht, Eps, ht, mul_sum]
  apply sum_le_sum
  intro k _
  calc
    _ = H.eigenvalues k * H.eigenvalues k ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (espectro_gram b k).2 (sq_nonneg _)

theorem suma_Q_cuadrado (b : Mat n) (hr : ‖b‖ < 1) :
    (∑ i, ∑ j, Q b i j ^ 2) ≤ ‖b‖^2 * Gamma b ^2 * Eps b := by
  rw [frob_traza, (mixtos b hr).2]
  calc
    _ ≤ Gamma b ^ 2 * ((B b)^3).trace := (cotas_traza_resolvente b hr 3 2).2
    _ ≤ Gamma b ^ 2 * (‖b‖^2 * Eps b) :=
      mul_le_mul_of_nonneg_left (traza_cubo_le b hr) (sq_nonneg _)
    _ = _ := by ring

theorem suma_Der_cuadrado (b : Mat n) (hr : ‖b‖ < 1) :
    (∑ i, ∑ j, Der b i j ^ 2) ≤ Gamma b ^2 * Eps b := by
  rw [frob_traza, (mixtos b hr).1]
  exact (cotas_traza_resolvente b hr 2 2).2

private theorem eig_lt (b : Mat n) (hr : ‖b‖ < 1) (i) :
    (gram_semidefinida b).isHermitian.eigenvalues i < 1 :=
  (espectro_gram b i).2.trans_lt (by
    nlinarith [mul_pos (sub_pos.mpr hr) (by positivity : 0 < 1+‖b‖)])

private theorem diagonal_resolvente (b : Mat n) (hr : ‖b‖ < 1) (p q : ℕ) (i : Fin n) :
    0 ≤ ((B b)^p * (G b)^q) i i ∧
    ((B b)^p * (G b)^q) i i ≤ Gamma b ^ q * ((B b)^p) i i := by
  let H := (gram_semidefinida b).isHermitian
  let x := H.eigenvalues
  let V := H.eigenvectorUnitary.val
  have hentry (l : ℕ) : ((B b)^p * (G b)^l) i i =
      ∑ k, V i k ^ 2 * (x k ^ p * ((1-x k)⁻¹)^l) := diagonal_potencias_resolvente H (eig_lt b hr) p l i
  have hp : ((B b)^p) i i = ∑ k, V i k ^2 * x k ^p := by simpa using hentry 0
  rw [hentry, hp, mul_sum]
  have hx (k) : 0 ≤ x k := (espectro_gram b k).1
  have hpos (k) : 0 < 1 - x k := sub_pos.mpr (eig_lt b hr k)
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hx k) _)
    (pow_nonneg (inv_nonneg.mpr (hpos k).le) _))), sum_le_sum (fun k _ => ?_)⟩
  have hgam : (1-x k)⁻¹ ≤ Gamma b :=
    (inv_le_inv₀ (hpos k) (inv_pos.mp (gamma_pos b hr))).mpr (sub_le_sub_left (espectro_gram b k).2 _)
  calc
    _ ≤ V i k ^ 2 * (x k ^ p * Gamma b ^ q) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hpos k).le) hgam _) (pow_nonneg (hx k) _))
      (sq_nonneg _)
    _ = _ := by ring

private theorem abs_entrada_Der (b : Mat n) (hr : ‖b‖ < 1) (i j : Fin n) :
    |Der b i j| ≤ Gamma b * (B b i i + B b j j)/2 := by
  let H := (gram_semidefinida b).isHermitian
  let V := H.eigenvectorUnitary.val
  let x := H.eigenvalues
  let w (k : Fin n) := x k * (1 - x k)⁻¹
  have hw (k) : 0 ≤ w k := mul_nonneg (espectro_gram b k).1 (inv_nonneg.mpr (sub_pos.mpr (eig_lt b hr k)).le)
  have formula (r c : Fin n) : Der b r c = ∑ k, V r k * V c k * w k := by
    simpa only [pow_one] using entrada_potencias_resolvente H (eig_lt b hr) 1 1 r c
  have maj (k) : |V i k * V j k * w k| ≤ (V i k * V i k * w k + V j k * V j k * w k)/2 := by
    rw [abs_mul, abs_of_nonneg (hw k), abs_mul]
    have h := mul_nonneg (sq_nonneg (|V i k| - |V j k|)) (hw k)
    simp only [sub_sq, sq_abs] at h
    nlinarith
  have diag (k : Fin n) : Der b k k ≤ Gamma b * B b k k := by
    simpa only [pow_one] using (diagonal_resolvente b hr 1 1 k).2
  calc
    _ = |∑ k, V i k * V j k * w k| := by rw [← formula]
    _ ≤ ∑ k, |V i k * V j k * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum (fun k _ => maj k)
    _ = (Der b i i + Der b j j)/2 := by rw [← sum_div, sum_add_distrib, ← formula, ← formula]
    _ ≤ _ := by linarith [diag i, diag j]

private theorem diag_gram_derecha {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (hm : m < n) (i : Fin n) : B (Centrada σ) i i = Razon m n / n := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hm).ne'
  have hd : (n : ℝ) - m ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hm))
  simp only [B, Matrix.mul_apply, Matrix.transpose_apply, ← sq, cuadrado_entrada hm,
    ← sum_div, sum_add_distrib, ← mul_sum, suma_ocupada_columna hσ, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold Razon
  field_simp
  ring

private theorem abs_entrada_Q {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (hm : m < n) (hr : ‖Centrada σ‖ < 1) (i j : Fin n) :
    |Q (Centrada σ) i j| ≤ Gamma (Centrada σ) * Real.sqrt ((Razon m n / n)*CotaDiagonal m n) := by
  let b := Centrada σ
  let g := Razon m n
  let δ := CotaDiagonal m n
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun k => b i k) (fun k => Der b k j)
  have hrow : ∑ k, b i k^2 = g/n := by
    simpa [Matrix.mul_apply, sq] using gram_diagonal hσ hm i
  have hc : ∑ k, Der b k j^2 = ((B b)^2 * (G b)^2) j j := by
    rw [← (mixtos b hr).1]
    simp [Matrix.mul_apply, sq]
  change (Q b i j)^2 ≤ _ at hcs
  rw [hrow, hc] at hcs
  have hd : ((B b)^2) j j ≤ δ := (diagonales_gram_cuadrado hσ hm j).1
  have hgd : 0 ≤ g/(n:ℝ) := hrow ▸ sum_nonneg (fun k _ => sq_nonneg _)
  have hdelta : 0 ≤ δ := by
    have hz := (diagonal_resolvente b hr 2 0 j).1
    simp only [pow_zero, mul_one] at hz
    exact hz.trans hd
  have hh : (Q b i j)^2 ≤ g/n * (Gamma b ^2*δ) :=
    hcs.trans (mul_le_mul_of_nonneg_left ((diagonal_resolvente b hr 2 2 j).2.trans
      (mul_le_mul_of_nonneg_left hd (sq_nonneg _))) hgd)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (gamma_pos b hr).le (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hgd hdelta)]
  linarith only [hh]

private theorem diag_exceso (b : Mat n) (hr : ‖b‖ < 1) (i : Fin n) :
    Der b i i - B b i i = ((B b)^2 * G b) i i := by
  have he := congrArg (fun M : Mat n => B b * M) (resolvente b hr).1
  change B b * G b = B b * (1 + B b*G b) at he
  rw [mul_add, mul_one, ← Matrix.mul_assoc, ← sq] at he
  simp [Der, he]

private theorem exceso_cotas (b : Mat n) (hr : ‖b‖ < 1) (i : Fin n) :
    0 ≤ Der b i i - B b i i ∧ Der b i i - B b i i ≤ Gamma b * ((B b)^2) i i := by
  rw [diag_exceso b hr]
  simpa only [pow_one] using diagonal_resolvente b hr 2 1 i

theorem cota_D {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (hm : m < n)
    (hr : ‖Centrada σ‖ < 1) (a : Fin n ⊕ Fin n) :
    0 ≤ D (Centrada σ) (Razon m n) a ∧
    D (Centrada σ) (Razon m n) a ≤ Gamma (Centrada σ) * CotaDiagonal m n := by
  let b := Centrada σ
  have hgam : Gamma bᵀ = Gamma b := by simp [Gamma, norm_trans]
  cases a with
  | inl i =>
    have hi : B bᵀ i i = Razon m n/n := by simpa only [B, transpose_transpose] using gram_diagonal hσ hm i
    have hdiag : ((B bᵀ)^2) i i ≤ CotaDiagonal m n := by
      simpa only [B, transpose_transpose] using (diagonales_gram_cuadrado hσ hm i).2
    change 0 ≤ -(-Izq b i i) - _ ∧ -(-Izq b i i) - _ ≤ _
    rw [neg_neg, izq_trans b hr, ← hi]
    have he := exceso_cotas bᵀ ((norm_trans b).trans_lt hr) i
    rw [hgam] at he
    exact ⟨he.1, he.2.trans (mul_le_mul_of_nonneg_left hdiag (gamma_pos b hr).le)⟩
  | inr i =>
    have hi : B b i i = Razon m n/n := diag_gram_derecha hσ hm i
    change 0 ≤ -(-Der b i i) - _ ∧ -(-Der b i i) - _ ≤ _
    rw [neg_neg, ← hi]
    have he := exceso_cotas b hr i
    exact ⟨he.1, he.2.trans (mul_le_mul_of_nonneg_left (diagonales_gram_cuadrado hσ hm i).1 (gamma_pos b hr).le)⟩

theorem cota_D_cuadrado {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (hm : m < n)
    (hr : ‖Centrada σ‖ < 1) :
    let b := Centrada σ
    (∑ a, D b (Razon m n) a ^ 2) ≤ 2 * Gamma b ^2 * CotaDiagonal m n * Eps b := by
  let b := Centrada σ
  let g := Razon m n
  let δ := CotaDiagonal m n
  change (∑ a, D b g a ^2) ≤ _
  have hd : 0 ≤ δ := by
    have hn : 0 < n := Nat.zero_lt_of_lt hm
    let i : Fin n := ⟨0, hn⟩
    have hz := (diagonal_resolvente b hr 2 0 i).1
    simp only [pow_zero, mul_one] at hz
    exact hz.trans (diagonales_gram_cuadrado hσ hm i).1
  calc
    _ ≤ ∑ a, (Gamma b * δ) * D b g a := by
      apply sum_le_sum; intro a _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (cota_D hσ hm hr a).2 (cota_D hσ hm hr a).1
    _ = (Gamma b * δ) * (2*T b) := by rw [← mul_sum, suma_D b g (Nat.zero_lt_of_lt hm) hr (traza_gram hσ hm)]
    _ ≤ (Gamma b * δ) * (2 * (Gamma b * Eps b)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (gamma_pos b hr).le hd)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [pow_one] using (cotas_traza_resolvente b hr 2 1).2
    _ = _ := by ring

private theorem cota_suma_ponderada {a x : Mat n} {u : ℝ} (ha : ∀ i j, |a i j| ≤ u) :
    |∑ i, ∑ j, a i j * x i j^2| ≤ u * ∑ i, ∑ j, x i j^2 := by
  calc
    _ ≤ ∑ i, |∑ j, a i j * x i j^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i j * x i j^2| := sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, u * x i j^2 := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x i j))]
      exact mul_le_mul_of_nonneg_right (ha i j) (sq_nonneg _)
    _ = _ := by simp only [← mul_sum]

private theorem cota_suma_cubos {a : Mat n} {u : ℝ} (ha : ∀ i j, |a i j| ≤ u) :
    |SumaCubo a| ≤ u * ∑ i, ∑ j, a i j^2 := by
  simpa only [SumaCubo, show ∀ x : ℝ, x^3 = x*x^2 from fun x => by ring] using cota_suma_ponderada (x := a) ha

private theorem cota_cubos_gram (b : Mat n) (hr : ‖b‖ < 1) {v : ℝ} (hv : 0 ≤ v)
    (hdiag : ∀ i, B b i i = v) : |SumaCubo (Der b)| ≤ Gamma b ^3 * v * Eps b := by
  have ha (i j) : |Der b i j| ≤ Gamma b*v := by
    have hh := abs_entrada_Der b hr i j
    rw [hdiag, hdiag] at hh
    linarith
  calc
    _ ≤ (Gamma b*v) * ∑ i, ∑ j, Der b i j^2 := cota_suma_cubos ha
    _ ≤ (Gamma b*v) * (Gamma b^2*Eps b) :=
      mul_le_mul_of_nonneg_left (suma_Der_cuadrado b hr) (mul_nonneg (gamma_pos b hr).le hv)
    _ = _ := by ring

private theorem abs_cinco (a b c d e : ℝ) :
    |a+b-c+d+e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a+b-c+d) e, abs_add_le (a+b-c) d, abs_sub (a+b) c, abs_add_le a b]

/-- Cota explícita de los cinco términos del resto del lema 3.3 [clase_b.tex:15–25]. -/
theorem cota_rem {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (hm : m < n) (hr : ‖Centrada σ‖ < 1) :
    let b := Centrada σ
    |Rem b (Razon m n)| ≤ ConstanteRem b (Razon m n) (CotaDiagonal m n) * Eps b := by
  let b := Centrada σ
  let g := Razon m n
  let N : ℝ := n
  let δ := CotaDiagonal m n
  let H := Gamma b
  let ρ := ‖b‖
  let ε := Eps b
  let d := D b g
  let ds := ∑ a, d a ^ 2
  let M := max 1 g
  let v := Real.sqrt ((g/N)*δ)
  let w := ρ/(1-ρ)
  let qsum := ∑ i, ∑ j, Q b i j^2
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hd : 0 < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hm)
  have hg : 0 ≤ g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hH := (gamma_pos b hr).le
  have hρ := norm_nonneg b
  have hw : 0 ≤ w := div_nonneg hρ (sub_pos.mpr hr).le
  have hM : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hδ : 0 ≤ δ := by
    let i : Fin n := ⟨0,Nat.zero_lt_of_lt hm⟩
    have hp := (diagonal_resolvente b hr 2 0 i).1
    simp only [pow_zero, mul_one] at hp
    exact hp.trans (diagonales_gram_cuadrado hσ hm i).1
  have hsq : 0 ≤ ds := sum_nonneg (fun a _ => sq_nonneg _)
  have ha : ds ≤ 2*H^2*δ*ε := cota_D_cuadrado hσ hm hr
  have hK : ‖K b‖ ≤ w := (forma_bloques b hr) ▸ norma_resolvente_bloque b hr
  have hb : |∑ a, ∑ c, d a * K b a c * d c| ≤ w * (2*H^2*δ*ε) :=
    (forma_cuadratica_le_norma (K b) d).trans (mul_le_mul hK ha hsq hw)
  have hR : |SumaCubo (Der b)| ≤ H^3*(g/N)*ε :=
    cota_cubos_gram b hr (div_nonneg hg hN.le) (diag_gram_derecha hσ hm)
  have hL : |SumaCubo (Izq b)| ≤ H^3*(g/N)*ε := by
    rw [izq_trans b hr]
    have hdiag (i) : B bᵀ i i = g/N := by
      simpa only [B, transpose_transpose] using gram_diagonal hσ hm i
    simpa only [Gamma, norm_trans, eps_trans] using
      cota_cubos_gram bᵀ ((norm_trans b).trans_lt hr) (div_nonneg hg hN.le) hdiag
  have hQ : qsum ≤ ρ^2 * H^2 * ε := suma_Q_cuadrado b hr
  have he (i j) : |b i j| ≤ M/N := by
    change |Centrada σ i j| ≤ _
    rw [centrada_entrada hm]
    split
    · rw [abs_div, abs_neg, abs_one, abs_of_nonneg hN.le]
      exact div_le_div_of_nonneg_right (le_max_left ..) hN.le
    · rw [abs_of_nonneg (div_nonneg hg hN.le)]
      exact div_le_div_of_nonneg_right (le_max_right ..) hN.le
  have hmix := (cota_suma_ponderada (x := Q b) he).trans
    (mul_le_mul_of_nonneg_left hQ (div_nonneg hM hN.le))
  have hq3 : |SumaCubo (Q b)| ≤ H*v*(ρ^2 * H^2 * ε) :=
    (cota_suma_cubos (abs_entrada_Q hσ hm hr)).trans
      (mul_le_mul_of_nonneg_left hQ (mul_nonneg hH (Real.sqrt_nonneg _)))
  have hv : N*v = Real.sqrt (g*N*δ) := by
    apply (sq_eq_sq₀ (mul_nonneg hN.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, show v^2 = (g/N)*δ from Real.sq_sqrt (mul_nonneg (div_nonneg hg hN.le) hδ),
      Real.sq_sqrt (mul_nonneg (mul_nonneg hg hN.le) hδ)]
    field_simp
  change |Rem b g| ≤ _
  calc
    _ ≤ |-(3/4)*N*ds| + |N/2*(∑ a, ∑ c, d a * K b a c * d c)| +
        |N/3*(SumaCubo (Izq b) + SumaCubo (Der b))| +
        |2*N*(∑ i, ∑ j, b i j * Q b i j ^ 2)| + |(2*N/3)*SumaCubo (Q b)| :=
      abs_cinco _ _ _ _ _
    _ ≤ (3/4)*N*(2*H^2*δ*ε) + N/2*(w*(2*H^2*δ*ε)) + N/3*(H^3*(g/N)*ε + H^3*(g/N)*ε) +
        2*N*(M/N * (ρ^2*H^2*ε)) + (2*N/3)*(H*v*(ρ^2*H^2*ε)) := by
      have hc := (abs_add_le (SumaCubo (Izq b)) (SumaCubo (Der b))).trans (add_le_add hL hR)
      simp only [abs_mul, abs_neg, abs_of_nonneg hN.le, abs_of_nonneg hsq, abs_div]
      norm_num
      gcongr
      simpa only [Fintype.sum_sum_type] using hb
    _ = _ := by
      change _ = ((3/2 + w)*H^2*N*δ + 2/3*H^3*g + 2*M*ρ^2*H^2 +
        2/3*H^3*ρ^2*Real.sqrt (g*N*δ))*ε
      rw [← hv]
      field_simp
      ring

/-- Lema 3.3. Error del coeficiente frente a la función explícita de la densidad. -/
theorem cota_coeficiente {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (hm : m < n) (hr : ‖Centrada σ‖ < 1) :
    let b := Centrada σ
    |fe (Normalizada σ) - f0 ((m : ℝ)/n)| ≤
      Constante3 b (Razon m n) (CotaDiagonal m n) * Eps b := by
  let b := Centrada σ
  let g := Razon m n
  let ε := Eps b
  let H := Gamma b
  have hε : 0 ≤ ε := (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)).trans (cotas_W_traza hσ hm hr).2.2.1
  have hg : ε ≤ ‖b‖^2 * g := (cotas_W_traza hσ hm hr).2.2.2
  have ht : ε ≤ T b ∧ T b ≤ H*ε := by simpa only [pow_one] using cotas_traza_resolvente b hr 2 1
  have ht' : ε ≤ Tdos b ∧ Tdos b ≤ H^2*ε := cotas_traza_resolvente b hr 2 2
  have ht0 := hε.trans ht.1
  have ht0' := hε.trans ht'.1
  have hsq : T b^2 ≤ H^2*(‖b‖^2*g)*ε := by
    calc
      _ ≤ (H*ε)^2 := pow_le_pow_left₀ ht0 ht.2 2
      _ = H^2 * (ε*ε) := by ring
      _ ≤ _ := by rw [mul_assoc (H^2)]; gcongr
  let r := Rem b g
  let C := ConstanteRem b g (CotaDiagonal m n)
  have hrem : |r| ≤ C*ε := cota_rem hσ hm hr
  have he := coeficiente_exacto hσ hm hr
  change fe _ = _ - (3/2)*T b + Tdos b + T b^2/2 + r at he
  change _ ≤ (3/2*H + H^2*(1 + ‖b‖^2*g/2) + C)*ε
  rw [he]
  apply abs_le.mpr
  rcases abs_le.mp hrem with ⟨hrl, hru⟩
  constructor <;> nlinarith only [hrl, hru, ht.2, ht'.2, ht0, ht0', hsq, sq_nonneg (T b)]

end CoefResidual
end Erdos725.Articulo1
