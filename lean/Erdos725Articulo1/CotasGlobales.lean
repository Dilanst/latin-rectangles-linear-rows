import Erdos725Articulo1.Coeficiente

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem factorial_log_superior {d : ℕ} (hd : 0 < d) :
    Real.log (d.factorial : ℝ) ≤ (d:ℝ)*Real.log d-d+1+Real.log d/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change Real.log (Stirling.stirlingSeq (k+1)) ≤ Real.log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_sqrt (by norm_num),
    Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) (Real.exp_pos _).ne',
    Real.log_exp] at h
  linarith

private theorem factorial_log_inferior {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*Real.log n-n ≤ Real.log (n.factorial : ℝ) := by
  have hu : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hv : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith [Stirling.le_log_factorial_stirling hn.ne']

/-- Brégman y las dos cotas uniformes de Stirling dan la cota de Y [bueno.tex:29–39]. -/
theorem Yfila_le_bregman (hB : HipBregman) {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}
    {c : ℝ} (hc : c < 1) (hmN : (m:ℝ) ≤ c*n) (hm : m < n) (hσ : EsLatino σ) :
    Yfila σ ≤ (1/(1-c))*(1 + Real.log n/2) := by
  let d := n-m
  have hd : 0 < d := Nat.sub_pos_of_lt hm
  have hcast : (d:ℝ) = (n:ℝ)-m := Nat.cast_sub hm.le
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : 0 < n := Nat.zero_lt_of_lt hm
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc1 : 0 < 1-c := sub_pos.mpr hc
  have hf (k : ℕ) : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp : 0 < (matriz (Residual σ)).permanent := by
    rw [← card_emparejamientos_eq_permanent]
    exact_mod_cast card_pos.mpr (existe_emparejamiento_residual hσ hm)
  have hb := hB n (Residual σ)
  rw [card_emparejamientos_eq_permanent] at hb
  simp only [residual_fila hσ,prod_const,card_univ,Fintype.card_fin] at hb
  have hlog := Real.log_le_log hp hb
  rw [Real.log_pow, Real.log_rpow (hf (n-m))] at hlog
  have hb' : Real.log (matriz (Residual σ)).permanent ≤ (n:ℝ)/d*Real.log (d.factorial:ℝ) := by
    convert hlog using 1
    dsimp [d]
    ring
  have hbase : 1-(m:ℝ)/n = (d:ℝ)/n := by rw [hcast]; field_simp
  have hy : Yfila σ = Real.log (matriz (Residual σ)).permanent - Real.log (n.factorial:ℝ) -
      n*(Real.log d-Real.log n) - Razon m n/2 := by
    rw [Yfila, Real.log_div hp.ne' (factorD_pos hm).ne', factorD, hbase,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (hf n).ne' (by positivity), Real.log_pow, Real.log_div hd0.ne' hn0.ne']
    unfold Razon
    ring
  have hnd : (n:ℝ)/d ≤ 1/(1-c) := (div_le_div_iff₀ hd0 hc1).mpr (by rw [hcast]; linarith)
  have hDlog : Real.log (d:ℝ) ≤ Real.log n := Real.log_le_log hd0 (by exact_mod_cast Nat.sub_le n m)
  have hR : 0 ≤ Razon m n := div_nonneg (Nat.cast_nonneg _) (hcast ▸ hd0.le)
  rw [hy]
  calc
    _ ≤ (n:ℝ)/d*((d:ℝ)*Real.log d-d+1+Real.log d/2) - (n*Real.log n-n) -
        n*(Real.log d-Real.log n) - Razon m n/2 := by
      have hd' := mul_le_mul_of_nonneg_left (factorial_log_superior hd) (div_nonneg hn0.le hd0.le)
      linarith [factorial_log_inferior hn]
    _ = (n:ℝ)/d*(1+Real.log d/2) - Razon m n/2 := by field_simp; ring
    _ ≤ (n:ℝ)/d*(1+Real.log d/2) := by linarith
    _ ≤ _ := by
      apply mul_le_mul hnd (by linarith) _ (by positivity)
      have := Real.log_nonneg (by exact_mod_cast hd : 1 ≤ (d:ℝ))
      linarith

/-- Cota de ε sin suponer una brecha espectral [bueno.tex:30,39]. -/
theorem traza_cuadrada_cota_global {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}
    {c : ℝ} (hc : c < 1) (hmN : (m:ℝ) ≤ c*n) (hm : m < n) (hσ : EsLatino σ) :
    (((Centrada σ)ᵀ * Centrada σ)^2).trace ≤ (1/(1-c))^3 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have hR : 0 ≤ Razon m n := div_nonneg (Nat.cast_nonneg _) hd.le
  have hupper : Razon m n ≤ 1/(1-c) := by
    rw [Razon, div_le_div_iff₀ hd (sub_pos.mpr hc)]
    have hmle : (m:ℝ) ≤ n := by exact_mod_cast hm.le
    have hh := mul_le_mul_of_nonneg_right hmle (sub_pos.mpr hc).le
    linarith
  calc
    _ ≤ ‖Centrada σ‖^2 * ((Centrada σ)ᵀ * Centrada σ).trace := traza_cuadrada_gram_le _
    _ ≤ (Razon m n)^2 * Razon m n := by
      rw [traza_gram hσ hm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg (Centrada σ))
        (norma_centrada_le_razon hσ hm) 2) hR
    _ = (Razon m n)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ hR hupper 3

end Erdos725.Articulo1
