import Erdos725Articulo1.ErrorVarianza
import Erdos725Articulo1.UmbralCasillas
import Erdos725Articulo1.ColaPolinomio

open Finset

namespace Erdos725.Articulo1
namespace VarianzaFila

variable {m n : ℕ}

private theorem momento_abs (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m+1<n) :
    mediaRect (fun R : Rect (m+1) n => |Zbar R i j|) ≤ Real.sqrt n := by
  let Z := fun R : Rect (m+1) n => Zbar R i j
  let L₀ : ℝ := L (m+1) n
  have hL : 0 < L₀ := by dsimp [L₀]; exact_mod_cast L_pos _ _ hmn.le
  have hN : (0:ℝ)<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hh := varianza_codigo_cota i j hij (show 1 ≤ m+1 by omega) hmn
  rw [media_subtipo] at hh
  push_cast at hh
  have hprod : ((m:ℝ)+1)*m*((n:ℝ)-(m+1)) ≤ n*((n:ℝ)-1)^2 := by
    rw [sq, ← mul_assoc]
    have h1 : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn.le
    have hd : 0 ≤ (n:ℝ)-(m+1) := by linarith
    exact mul_le_mul (mul_le_mul h1 (by linarith) (Nat.cast_nonneg m) (Nat.cast_nonneg n))
      (by linarith) hd (mul_nonneg (Nat.cast_nonneg n) hN.le)
  have hvar : (∑ R, Z R ^ 2) / L₀ ≤ n := by
    apply le_trans _ ((div_le_iff₀ (sq_pos_of_pos hN)).mpr hprod)
    simpa only [Z,Zbar,centro,L₀,add_sub_cancel_right] using hh
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Rect (m+1) n => (1:ℝ)) (fun R => |Z R|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  change (∑ R, |Z R|)^2 ≤ L₀ * ∑ R, (Z R)^2 at hcs
  change (∑ R, |Z R|) / L₀ ≤ _
  apply (div_le_iff₀ hL).mpr
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) hL.le)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ ≤ L₀ * ∑ R, (Z R)^2 := hcs
    _ ≤ L₀ * (n * L₀) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hvar) hL.le
    _ = _ := by ring

private theorem media_con_resta (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m+1 ≤ n) :
    lambda m n * mediaRect (fun R : Rect (m+1) n => (Zbar R i j)^2) =
      mediaFilas (fun R : Rect (m+1) n => fun r => Vfila R r i j - Zbar R i j*xi R i j) := by
  unfold Zbar
  rw [identidad_B1 i j hij hm hmn]
  have hL : (0 : ℝ) < L (m+1) n := by exact_mod_cast L_pos _ _ hmn
  have hM : (0 : ℝ) < (m:ℝ)+1 := by positivity
  simp only [mediaFilas,mediaRect,Vfila,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_succ,← mul_sum]
  field_simp

private theorem media_error_filas (f : Rect (m+1) n → Fin (m+1) → ℝ) (g : Rect (m+1) n → ℝ)
    (a : ℝ) (hmn : m+1 ≤ n) (hh : ∀ R r, |f R r-a| ≤ g R) :
    |mediaFilas f - a| ≤ mediaRect g := by
  let L₀ : ℝ := L (m+1) n
  let M : ℝ := m+1
  have hL : 0 < L₀ := by dsimp [L₀]; exact_mod_cast L_pos _ _ hmn
  have hM : 0 < M := by dsimp [M]; positivity
  have he : mediaFilas f - a = (∑ R, ∑ r, (f R r-a))/(L₀*M) := by
    simp only [mediaFilas, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe,
      Fintype.card_fin, Nat.cast_succ, nsmul_eq_mul]
    change _ / (L₀*M) - a = (_ - L₀*(M*a))/(L₀*M)
    field_simp
  rw [he,abs_div,abs_of_pos (mul_pos hL hM)]
  have s : |∑ R, ∑ r, (f R r-a)| ≤ M*∑ R, g R := by
    calc
      _ ≤ ∑ R, |∑ r, (f R r-a)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ R, ∑ r, |f R r-a| := sum_le_sum fun R _ => abs_sum_le_sum_abs _ _
      _ ≤ ∑ R, ∑ _r : Fin (m+1), g R := sum_le_sum fun R _ => sum_le_sum fun r _ => hh R r
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,← mul_sum]; rfl
  calc
    _ ≤ (M*∑ R, g R)/(L₀*M) := div_le_div_of_nonneg_right s (mul_pos hL hM).le
    _ = _ := by change _ = _ / L₀; field_simp

private theorem media_cota_general (Z e : Rect (m+1) n → ℝ) (A B : ℝ) (hmn : m+1 ≤ n) (hn : 0<n) :
    mediaRect (fun R => (A+B*|Z R|)/n + (8*n)*e R) =
      (A+B*mediaRect (fun R => |Z R|))/n + (8*n)*mediaRect e := by
  have hL : (0 : ℝ) < L (m+1) n := by exact_mod_cast L_pos _ _ hmn
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [mediaRect,sum_add_distrib, ← sum_div, ← mul_sum, sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul]
  change ((↑(L (m+1) n)*A + B*_)/n + _)/_ = _
  field_simp

private theorem quitar_lambda {N M V U : ℝ} (hN : 2 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N) (hU : 0 ≤ U)
    (he : |(2*(N-1)/(M*(N-M+1)))*V - 2*(M/N)*(1-M/N)| ≤ U / Real.sqrt N) :
    |V - N*(M/N)^2*(1-M/N)^2| ≤ (U+4)*Real.sqrt N := by
  let τ := M/N
  let l := 2*(N-1)/(M*(N-M+1))
  have hn : 0<N := by linarith
  have hn1 : 0<N-1 := by linarith
  have hm : 0<M := by linarith
  have hd : 0<N-M+1 := by linarith
  have hl : 0<l := div_pos (by linarith) (mul_pos hm hd)
  have hs := Real.sqrt_pos.mpr hn
  have hsq := Real.sq_sqrt hn.le
  have hs1 : 1 ≤ Real.sqrt N := by nlinarith [hs.le]
  have hlinv : 1/l ≤ N := by
    apply (div_le_iff₀ hl).mpr
    change 1 ≤ N*(2*(N-1)/(M*(N-M+1)))
    rw [← mul_div_assoc, le_div_iff₀ (mul_pos hm hd)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hMN) (sub_nonneg.mpr hM), sq_nonneg (N-M)]
  have hτ0 : 0 ≤ τ := div_nonneg hm.le hn.le
  have hτ : τ ≤ 1 := (div_le_one hn).mpr hMN
  have hmain : |2*τ*(1-τ)/l - N*τ^2*(1-τ)^2| ≤ 4 := by
    have hid : 2/l - N*τ*(1-τ) = M*(2*N-M)/(N*(N-1)) := by
      dsimp [l,τ]; field_simp; ring
    have hlb : 0 ≤ M*(2*N-M)/(N*(N-1)) := by apply div_nonneg (mul_nonneg hm.le (by linarith)) (by positivity)
    have hub : M*(2*N-M)/(N*(N-1)) ≤ 4 := by
      apply (div_le_iff₀ (mul_pos hn hn1)).mpr
      nlinarith [sq_nonneg (N-M), mul_nonneg hn.le (by linarith : 0 ≤ N-2)]
    rw [show 2*τ*(1-τ)/l - N*τ^2*(1-τ)^2 = τ*(1-τ)*(2/l - N*τ*(1-τ)) by ring, hid,
      abs_of_nonneg (mul_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hτ)) hlb)]
    exact (mul_le_mul_of_nonneg_right (mul_le_one₀ hτ (sub_nonneg.mpr hτ) (sub_le_self _ hτ0)) hlb).trans (by simpa)
  have herr : |V-2*τ*(1-τ)/l| ≤ U*Real.sqrt N := by
    rw [show V-2*τ*(1-τ)/l = (1/l)*(l*V-2*τ*(1-τ)) by field_simp, abs_mul, abs_of_pos (one_div_pos.mpr hl)]
    calc
      _ ≤ N*(U/Real.sqrt N) := mul_le_mul hlinv he (abs_nonneg _) hn.le
      _ = _ := by field_simp; nlinarith [hsq]
  change |V-N*τ^2*(1-τ)^2| ≤ _
  have hh := (abs_sub_le V (2*τ*(1-τ)/l) (N*τ^2*(1-τ)^2)).trans (add_le_add herr hmain)
  linarith

private theorem limite_varianza {c U : ℝ} (hc0 : 0<c) (hc : c<1) (hU : 0 ≤ U)
    (hm : 1 ≤ m) (hmc : (m:ℝ)+1 ≤ c*n) (hmn : m+1<n) (i j : Fin n) (hij : i ≠ j)
    (hcontrol : ∀ R : Rect (m+1) n, EsBueno c R.val → ∀ r,
      ControlCasillas (borrar r R) ((n:ℝ)-m) (U/n))
    (hbad : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2) :
    let M := 1/(1-c)
    |mediaRect (fun R : Rect (m+1) n => (Zbar R i j)^2) -
      n*(((m:ℝ)+1)/n)^2*(1-((m:ℝ)+1)/n)^2| ≤ (8*U+4*M + (2*M+2*U) + 12)*Real.sqrt n := by
  classical
  let N : ℝ := n
  let M := 1/(1-c)
  let τ : ℝ := ((m:ℝ)+1)/n
  let A := 8*U + 4*M
  let B := 2*M+2*U
  let z := fun R : Rect (m+1) n => Zbar R i j
  let t := fun R : Rect (m+1) n => if EsBueno c R.val then (0 : ℝ) else 1
  let W := fun R : Rect (m+1) n => fun r => Vfila R r i j - z R*xi R i j
  have hN2 : 2 ≤ N := by dsimp [N]; exact_mod_cast (show 2≤n by omega)
  have hN : 0<N := by linarith
  have hM : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd : (0:ℝ) < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hmj : (n:ℝ)/((n:ℝ)-m) ≤ M := by
    apply (div_le_div_iff₀ hd (sub_pos.mpr hc)).mpr
    nlinarith
  have hpoint (R : Rect (m+1) n) (r) :
      |W R r-2*τ*(1-τ)| ≤ (A+B*|z R|)/N + (8*N)*t R := by
    by_cases hR : EsBueno c R.val
    · have he := cota_buena_puntual R r hij hm hmn.le hU hmj (hcontrol R hR)
      simpa only [t,if_pos hR,mul_zero,add_zero] using he
    · have he := cota_global_puntual R r hij hm hmn.le
      simp only [t,if_neg hR,mul_one]
      exact he.trans (le_add_of_nonneg_left (by positivity))
  have he := media_error_filas W (fun R => (A+B*|z R|)/N + (8*N)*t R) (2*τ*(1-τ)) hmn.le hpoint
  have hi := media_con_resta i j hij hm hmn.le
  change lambda m n * mediaRect (fun R => (z R)^2) = mediaFilas W at hi
  rw [← hi, media_cota_general z t A B hmn.le (by omega)] at he
  have hj : |lambda m n * mediaRect (fun R => (z R)^2) - 2*τ*(1-τ)| ≤
      (A+B+8)/Real.sqrt N := by
    have habs := momento_abs i j hij hm hmn
    have hs := Real.sqrt_pos.mpr hN
    have heq := Real.sq_sqrt hN.le
    have hs1 : 1 ≤ Real.sqrt N := by nlinarith [hs.le]
    calc
      _ ≤ _ := he
      _ ≤ (A+B*Real.sqrt N)/N + (8*N)*(1/N^2) := by
        exact add_le_add (div_le_div_of_nonneg_right (add_le_add (le_refl A) (mul_le_mul_of_nonneg_left habs hB)) hN.le)
          (mul_le_mul_of_nonneg_left hbad (by positivity))
      _ = (A+8+B*Real.sqrt N)/N := by field_simp; ring
      _ ≤ ((A+8)*Real.sqrt N + B*Real.sqrt N)/N := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hs1
      _ = _ := by field_simp; linear_combination (A+B+8)*heq
  have hh := quitar_lambda hN2 (show (1:ℝ) ≤ m+1 by linarith [Nat.cast_nonneg (α := ℝ) m]) (show (m:ℝ)+1 ≤ N by
    dsimp [N]; exact_mod_cast hmn.le) (show 0 ≤ A+B+8 by positivity) (V := mediaRect (fun R => (z R)^2))
  have eq : N-((m:ℝ)+1)+1 = N-m := by ring
  specialize hh (by rw [eq]; exact hj)
  convert hh using 1
  dsimp [A,B,M,z,τ,N]
  ring

end VarianzaFila

open VarianzaFila in
/-- Proposición 7.1, varianza del codegrado de dos columnas distintas para densidad acotada. -/
theorem varianza_codigo_lineal (hC : HipCasillas) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ nV : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, nV ≤ n → 2 ≤ m → (m:ℝ) ≤ c*n →
      ∀ i j : Fin n, i ≠ j →
      |mediaLat m n (fun R => ((Codigo R i j : ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) -
        n*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2| ≤ C*Real.sqrt n := by
  obtain ⟨nU,U,hU,hu⟩ := control_casillas_bueno hC hc0 hc
  let M := 1/(1-c)
  let C := 8*U+4*M+(2*M+2*U)+12
  have hM : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  have ha : 0 < 2*(radioBueno c)^2 := by
    dsimp [radioBueno]
    have hp := sub_pos.mpr hc
    positivity
  obtain ⟨nB,hB⟩ := cola_polinomio_exponencial ha 1 2
  obtain ⟨nT,hT⟩ := exists_nat_ge (40/(1-c)^2)
  refine ⟨max nU (max nB nT), C, by dsimp [C]; positivity, ?_⟩
  intro n k hn hk hkn i j hij
  cases k with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have hmc : (m:ℝ)+1 ≤ c*n := by simpa only [Nat.cast_succ] using hkn
    have hnT := hT.trans (show (nT:ℝ) ≤ n by exact_mod_cast (show nT ≤ n by omega))
    have hn0 : (0:ℝ)<n := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hnT
    have hmn : m+1<n := by
      have he : (m:ℝ)+1 < n := by nlinarith [mul_pos (sub_pos.mpr hc) hn0]
      exact_mod_cast he
    have hb := prob_no_bueno hc hnT (show 1 ≤ m + 1 by omega) hkn
    rw [media_subtipo] at hb
    have hbad : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2 := by
      apply hb.trans
      simpa only [Real.rpow_two,one_mul,neg_mul] using hB n (by omega)
    have hv := limite_varianza hc0 hc hU hm hmc hmn i j hij (hu n m (by omega) hmc) hbad
    rw [media_subtipo]
    simpa only [mediaRect,Zbar,centro,Nat.cast_succ,add_sub_cancel_right] using hv

end Erdos725.Articulo1
