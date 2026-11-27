import Erdos725Articulo1.DiscoPropagador

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Propagador

/-- Parte de primer orden en la función del propagador. -/
noncomputable def primerOrden {n : ℕ} (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : ℂ :=
  n*((-(3/4:ℂ))*∑ i, C i i^2 +
    ∑ i, ∑ j, (C i i*C i j*C j j/2+(C i j)^3/3))

theorem cota_primer_orden {n : ℕ} (hn : 0<n) (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {a b : ℝ} (ha : 0≤a) (he : ∀ i j, ‖C i j‖ ≤ a/n) (hf : ∀ i, ∑ j, ‖C i j‖ ≤ b) :
    ‖primerOrden C‖ ≤ a^2*(3/2+5*b/3) := by
  let u := a/(n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hu : 0≤u := div_nonneg ha hn'.le
  have card (x : ℝ) : (∑ _i : Fin n ⊕ Fin n, x) = (2*(n:ℝ))*x := by
    simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]; ring
  have diag (i : Fin n ⊕ Fin n) : ‖C i i ^ 2‖ ≤ u^2 := by rw [norm_pow]; gcongr; exact he i i
  have pair (i j : Fin n ⊕ Fin n) :
      ‖C i i*C i j*C j j/2+C i j^3/3‖ ≤ (5/6:ℝ)*u^2*‖C i j‖ := by
    apply (norm_add_le ..).trans
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    have h2 : ‖C i j‖^2 ≤ u^2 := pow_le_pow_left₀ (norm_nonneg _) (he i j) _
    have ha1 : ‖C i i‖*‖C i j‖*‖C j j‖ ≤ u*‖C i j‖*u := by gcongr <;> apply he
    have ha2 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (C i j))
    nlinarith
  have d : ‖∑ i, C i i^2‖ ≤ (2*(n:ℝ))*u^2 :=
    (norm_sum_le ..).trans ((sum_le_sum (fun i _ => diag i)).trans_eq (card _))
  have f (i : Fin n ⊕ Fin n) : ‖∑ j, (C i i*C i j*C j j/2+C i j^3/3)‖ ≤ (5/6:ℝ)*u^2*b := by
    apply (norm_sum_le ..).trans ((sum_le_sum (fun j _ => pair i j)).trans _)
    rw [← mul_sum]; gcongr; exact hf i
  have ff := (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => f i)).trans_eq (card _))
  unfold primerOrden
  rw [norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (Nat.cast_nonneg n)).trans
  rw [norm_mul,norm_neg,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  calc
    _ ≤ (n:ℝ)*((3/4)*((2*n)*u^2)+(2*n)*((5/6)*u^2*b)) := by gcongr
    _ = _ := by dsimp [u]; field_simp; ring

/-- Cota uniforme en todo el disco, con los dos números del Lema A.1. -/
theorem primer_orden_disco {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ)
    {z : ℂ} (hz : ‖z‖≤radio γ) :
    let P := z • (simetrico Q).map Complex.ofRealHom
    ‖primerOrden (P*(1+P)⁻¹)‖ ≤ (12*M/γ)^2*(3/2+5*(7*Real.sqrt M/γ)/3) := by
  let P := z • (simetrico Q).map Complex.ofRealHom
  have hh (a b : Fin n ⊕ Fin n) := (nucleo_complejo hn hQ hM hγ h hg hgap hz a b).2.2
  apply cota_primer_orden hn _ (by positivity)
  · intro a b
    apply (hh a b).trans
    convert (mayorante_entrada hn hQ hM hγ h hg hgap a b).2 using 1
    ring
  · intro a
    exact (sum_le_sum (fun b _ => hh a b)).trans (suma_mayorante hn hQ hM hγ h hg hgap a)

end Erdos725.Articulo1.Propagador
