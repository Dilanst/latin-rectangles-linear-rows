import Erdos725Articulo1.MediaSublineal
import Erdos725Articulo1.Coeficiente

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem integra_desplazamiento {m n : ℕ} (hmn : m ≤ n) (Y E : ↥(Lat m n) → ℝ) (a r : ℝ)
    (h : ∀ x, |Y x-a| ≤ 1/2 ∧ |Y x-a| ≤ E x+r) :
    |Real.log ((∑ x, Real.exp (Y x))/(L m n : ℝ)) - a| ≤
      2*((∑ x, E x)/(L m n : ℝ)+r) := by
  let w := 1/(L m n : ℝ)
  have hn : (0 : ℝ) < L m n := by exact_mod_cast L_pos _ _ hmn
  have hw : 0 < w := by dsimp [w]; positivity
  have hc : ∑ _x : ↥(Lat m n), w = 1 := by
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    change (L m n : ℝ) * (1/L m n) = 1
    field_simp
  have hlog := log_media_exp_acotada (fun _ => w) (fun x => Y x-a) (fun _ => hw.le) hc (fun x => (h x).1)
  have hY : 0 < (∑ x : ↥(Lat m n), Real.exp (Y x))/(L m n : ℝ) := by
    haveI : Nonempty ↥(Lat m n) := (Lat m n).card_pos.mp (L_pos _ _ hmn) |>.to_subtype
    positivity
  have hleft : (∑ x, w * Real.exp (Y x-a)) = ((∑ x, Real.exp (Y x))/(L m n : ℝ)) / Real.exp a := by
    simp only [Real.exp_sub, ← mul_sum, ← sum_div]
    dsimp [w]; ring
  rw [hleft, Real.log_div hY.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  apply hlog.trans
  gcongr 2 * ?_
  calc
    _ ≤ ∑ x, w * (E x + r) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).2 hw.le
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hc, one_mul, ← mul_sum]; dsimp [w]; ring

/-- Deducción del teorema a partir de la cota uniforme del coeficiente de 3.3 y de (L*).
La cota de 3.3 se requiere sólo para la subclase que alcanza n/4. -/
theorem sublineal_de_coeficiente (hL : HipLestrella) {D : ℝ} (_hD : 0 ≤ D)
    (hcoef : ∀ {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}, EsLatino σ → 1 ≤ m → 4*m ≤ n →
      |fe (Normalizada σ)-f0 ((m:ℝ)/n)| ≤ D*(((Centrada σ)ᵀ*Centrada σ)^2).trace) : TeoremaS := by
  obtain ⟨n0,C,hC⟩ := factorizacion_fila hL (M0 := 4/3) (γ := 2/3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q,hq⟩ := exists_nat_ge (max (2*D) (4*|C|)+2)
  apply sublineal_de_filas (N := max n0 q) (C := 48+2*|C|) (by positivity)
  intro n m hN hm4 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hqn : q ≤ n := le_trans (le_max_right _ _) hN
  have hqn' : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hC4 : 4*|C| ≤ n := by linarith [le_max_right (2*D) (4*|C|)]
  have hD2 : 2*D ≤ n := by linarith [le_max_left (2*D) (4*|C|)]
  have hmn : m < n := by omega
  by_cases hm : m = 0
  · subst m
    simp [media_exp_Yfila (show 0 < n from hn), L_cero, L_uno, factorD, f0, Nat.factorial_ne_zero]
    positivity
  have hm' : 1 ≤ m := by omega
  let ε (x : ↥(Lat m n)) := (((Centrada x.val)ᵀ * Centrada x.val)^2).trace
  let a := f0 ((m:ℝ)/n)/n
  have h4 : 4*(m:ℝ) ≤ n := by exact_mod_cast hm4
  have hrat : 1/(1-(m:ℝ)/n) ≤ 4/3 := by
    have hτ : (m:ℝ)/n ≤ 1/4 := (div_le_iff₀ hn').mpr (by linarith)
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hg : Razon m n ≤ 1/3 := by
    unfold Razon
    apply (div_le_iff₀ (sub_pos.mpr (show (m:ℝ) < n by exact_mod_cast hmn))).mpr
    linarith
  have hrow (x : ↥(Lat m n)) : |Yfila x.val-a| ≤ 1/2 ∧ |Yfila x.val-a| ≤ ε x + |C|/(n:ℝ)^2 := by
    have hx := (mem_filter.mp x.property).2
    have hb := (norma_centrada_le_razon hx hmn).trans hg
    have hopp : ‖Centrada x.val‖ ≤ 1-(2:ℝ)/3 := by linarith
    have hw := cotas_W_traza hx hmn (by linarith : ‖Centrada x.val‖ < 1)
    change ε x/4 ≤ Wfila x.val ∧ Wfila x.val ≤ (1-‖Centrada x.val‖^2)⁻¹*ε x/4 ∧
      (Razon m n)^2/n ≤ ε x ∧ ε x ≤ ‖Centrada x.val‖^2*Razon m n at hw
    have he0 : 0 ≤ ε x := (by positivity : 0 ≤ (Razon m n)^2/n).trans hw.2.2.1
    have hb2 : ‖Centrada x.val‖^2 ≤ (1/3:ℝ)^2 := by gcongr
    have hinv : (1-‖Centrada x.val‖^2)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (by nlinarith)]
      nlinarith
    have hW : |Wfila x.val| ≤ ε x/2 := by
      rw [abs_of_nonneg (by linarith [hw.1])]
      linarith [hw.2.1, mul_le_mul_of_nonneg_right hinv he0]
    have heTop : ε x ≤ 1/27 := calc
      _ ≤ _ := hw.2.2.2
      _ ≤ (1/3:ℝ)^2*(1/3) := mul_le_mul hb2 hg (div_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (by exact_mod_cast hmn.le))) (by positivity)
      _ = _ := by norm_num
    obtain ⟨r, heq,hr⟩ := hC n m (le_trans (le_max_left _ _) hN) hmn x.val hx hrat hopp
    have hfc : |(fe (Normalizada x.val)-f0 ((m:ℝ)/n))/n| ≤ ε x/2 := by
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      linarith [hcoef hx hm' hm4, mul_le_mul_of_nonneg_right hD2 he0]
    have ht : |Yfila x.val-a| ≤ ε x + |C|/(n:ℝ)^2 := calc
      _ = |(Wfila x.val + (fe (Normalizada x.val)-f0 ((m:ℝ)/n))/n)+r| := by rw [heq]; dsimp [a]; congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (|Wfila x.val| + |(fe (Normalizada x.val)-f0 ((m:ℝ)/n))/n|)+|r| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith [div_le_div_of_nonneg_right (le_abs_self C) (sq_nonneg (n:ℝ))]
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hc : |C|/(n:ℝ)^2 ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hn'.le (show 0 ≤ (n:ℝ)-1 by linarith)])
    exact ⟨ht.trans (by linarith), ht⟩
  have h := integra_desplazamiento hmn.le (fun x => Yfila x.val) ε a (|C|/(n:ℝ)^2) hrow
  dsimp only at h
  rw [← media_subtipo (m := m) (n := n) (fun σ => Real.exp (Yfila σ))] at h
  have he := media_epsilon_uniforme hm' hmn (by omega)
  rw [media_subtipo] at he
  change _ ≤ 24*(m:ℝ)^2/(n:ℝ)^3 at he
  change |Real.log _ - a| ≤ _ 
  apply h.trans
  change (∑ x, ε x)/(L m n : ℝ) ≤ _ at he
  calc
    _ ≤ 2*(24*(m:ℝ)^2/(n:ℝ)^3 + |C|/(n:ℝ)^2) := by gcongr
    _ ≤ _ := by
      have hExtra : 0 ≤ 2*|C| * ((m:ℝ)^2/(n:ℝ)^3) + 48/(n:ℝ)^2 := by positivity
      linear_combination hExtra

end Erdos725.Articulo1
