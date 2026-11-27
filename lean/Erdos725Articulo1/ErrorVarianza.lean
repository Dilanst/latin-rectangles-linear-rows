import Erdos725Articulo1.CasillasFila

open Finset

namespace Erdos725.Articulo1.VarianzaFila

variable {m n : ℕ}

noncomputable def Vfila (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) : ℝ :=
  alfa R r i j*(1-alfa R r i j) + alfa R r j i*(1-alfa R r j i) + 2*kappa R r i j

noncomputable def Zbar (R : Rect (m+1) n) (i j : Fin n) : ℝ := Codigo R.val i j - centro m n

private theorem cota_chi (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :
    0 ≤ chi R.val r i j ∧ chi R.val r i j ≤ 1 := by unfold chi; split <;> norm_num

private theorem diferencia_ancho (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hm : 1 ≤ m) (hmn : m+1 ≤ n) :
    |ancho R r i j/((n:ℝ)-m) - ((m:ℝ)+1)/n| ≤ (|Zbar R i j|+2)/((n:ℝ)-m) := by
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hN1 : (0:ℝ)<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hM : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn
  have hd : (0:ℝ)<(n:ℝ)-m := by linarith
  let e : ℝ := ((m:ℝ)+1)*m/(n*((n:ℝ)-1))
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by
    apply (div_le_one (mul_pos hN hN1)).mpr
    exact mul_le_mul hM (by linarith) (Nat.cast_nonneg _) hN.le
  have he : ancho R r i j - ((n:ℝ)-m)*(((m:ℝ)+1)/n) =
      -Zbar R i j + (chi R.val r i j + chi R.val r j i - 1 - e) := by
    have hx := diferencia_codigo (mem_filter.mp R.property).2 r hij
    unfold ancho borrar Zbar centro
    dsimp only [e]
    field_simp [hN.ne',hN1.ne'] at ⊢
    linear_combination ((n:ℝ)*((n:ℝ)-1))*hx
  have hmain : |chi R.val r i j + chi R.val r j i - 1 - e| ≤ 2 := by
    obtain ⟨a,b⟩ := cota_chi R r i j
    obtain ⟨u,v⟩ := cota_chi R r j i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show ancho R r i j/((n:ℝ)-m) - ((m:ℝ)+1)/n =
      (ancho R r i j - ((n:ℝ)-m)*(((m:ℝ)+1)/n))/((n:ℝ)-m) by field_simp, abs_div, he, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  exact (abs_add_le ..).trans (add_le_add (le_of_eq (abs_neg _)) hmain)

private theorem lipschitz_bernoulli {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |a*(1-a)-b*(1-b)| ≤ |a-b| := by
  rw [show a*(1-a)-b*(1-b)=(a-b)*(1-a-b) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem cota_xi (R : Rect (m+1) n) {i j : Fin n} (hmn : m<n) {u : ℝ}
    (h : ∀ r, |alfa R r i j - ancho R r i j/((n:ℝ)-m)| ≤ u ∧
      |alfa R r j i - ancho R r i j/((n:ℝ)-m)| ≤ u) : |xi R i j| ≤ 2*u := by
  let d : ℝ := (n:ℝ)-m
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hmn)
  have hM : 0<(m:ℝ)+1 := by positivity
  have he (r) : |theta R r i j| ≤ d*(2*u) := by
    have eq : theta R r i j = d*((alfa R r i j - ancho R r i j/d) + (alfa R r j i-ancho R r i j/d)) := by
      unfold theta
      change d*(_+_) - _ = _
      field_simp
      ring
    rw [eq, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (by linarith [(h r).1,(h r).2])) hd.le
  change |-(∑ r, theta R r i j)/(((m:ℝ)+1)*d)| ≤ _
  rw [abs_div, abs_neg, abs_of_pos (mul_pos hM hd)]
  apply (div_le_iff₀ (mul_pos hM hd)).mpr
  calc
    _ ≤ ∑ r, |theta R r i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin (m+1), d*(2*u) := sum_le_sum fun r _ => he r
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem cota_buena_puntual (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hm : 1 ≤ m) (hmn : m+1 ≤ n) {U M : ℝ} (hU : 0 ≤ U)
    (hM : (n:ℝ)/((n:ℝ)-m) ≤ M)
    (hc : ∀ r, ControlCasillas (borrar r R) ((n:ℝ)-m) (U/n)) :
    let τ := ((m:ℝ)+1)/n
    |(Vfila R r i j - Zbar R i j * xi R i j) - 2*τ*(1-τ)| ≤
      (8*U+4*M + (2*M+2*U)*|Zbar R i j|)/n := by
  let τ : ℝ := ((m:ℝ)+1)/n
  let N : ℝ := n
  let d : ℝ := (n:ℝ)-m
  let z := Zbar R i j
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hτ : 0 ≤ τ := div_nonneg (by positivity) hN.le
  have hτ' : τ ≤ 1 := (div_le_one hN).mpr (by dsimp [N]; exact_mod_cast hmn)
  have hUN : 0 ≤ U/N := div_nonneg hU hN.le
  have hU' (q) := alfa_de_control R q hij (by omega) hUN (hc q)
  have hU'' (q) := alfa_de_control R q hij.symm (by omega) hUN (hc q)
  have hxi : |xi R i j| ≤ 2*(U/N) := cota_xi R (by omega) (fun q =>
    ⟨hU' q, by simpa only [ancho_sim R q j i] using hU'' q⟩)
  have hmain := diferencia_ancho R r hij hm hmn
  have hbern (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (he : |a-ancho R r i j/d| ≤ U/N) :
      |a*(1-a)-τ*(1-τ)| ≤ U/N + (|z|+2)/d := by
    apply (lipschitz_bernoulli ha.1 ha.2 hτ hτ').trans
    exact (abs_sub_le a (ancho R r i j/d) τ).trans (add_le_add he hmain)
  have ha := hbern _ (rango_alfa R r hij) (hU' r)
  have hb := hbern _ (rango_alfa R r hij.symm) (by simpa only [ancho_sim R r j i] using hU'' r)
  have hk := kappa_de_control R r hij (by omega) hUN (hc r)
  have ht : |(Vfila R r i j - z*xi R i j) - 2*τ*(1-τ)| ≤
      2*(U/N + (|z|+2)/d) + 2*(3*(U/N)) + |z| * (2*(U/N)) := by
    have hzxi := mul_le_mul_of_nonneg_left hxi (abs_nonneg z)
    rw [← abs_mul] at hzxi
    unfold Vfila
    rcases abs_le.mp ha with ⟨a1,a2⟩
    rcases abs_le.mp hb with ⟨b1,b2⟩
    rcases abs_le.mp hk with ⟨k1,k2⟩
    rcases abs_le.mp hzxi with ⟨u1,u2⟩
    apply abs_le.mpr
    constructor <;> linarith
  refine ht.trans ?_
  have hratio : (|z|+2)/d ≤ M*(|z|+2)/N := by
    apply (le_div_iff₀ hN).mpr
    have hh := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ |z|+2)
    change N/d*(|z|+2) ≤ _ at hh
    linarith only [show (|z|+2)/d*N = N/d*(|z|+2) by ring, hh]
  change _ ≤ (8*U+4*M+(2*M+2*U)*|z|)/N
  calc
    _ ≤ 2*(U/N + M*(|z|+2)/N) + 2*(3*(U/N)) + |z| * (2*(U/N)) := by gcongr
    _ = _ := by ring

theorem cota_Zbar (R : Rect (m+1) n) (i j : Fin n) (hm : 1 ≤ m) (hmn : m+1 ≤ n) :
    |Zbar R i j| ≤ n := by
  have hN : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hM : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn
  have hc : Codigo R.val i j ≤ m+1 := (card_le_card inter_subset_left).trans_eq
    (card_simbolos (mem_filter.mp R.property).2 i)
  have hc' : (Codigo R.val i j : ℝ) ≤ n := by exact_mod_cast hc.trans hmn
  have h0 : 0 ≤ centro m n := div_nonneg (by positivity) hN.le
  have hμ : centro m n ≤ n := (div_le_iff₀ hN).mpr (mul_le_mul hM (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold Zbar
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Codigo R.val i j)],by linarith⟩

theorem cota_global_puntual (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hm : 1 ≤ m) (hmn : m+1 ≤ n) :
    let τ := ((m:ℝ)+1)/n
    |(Vfila R r i j - Zbar R i j * xi R i j) - 2*τ*(1-τ)| ≤ 8*n := by
  let τ : ℝ := ((m:ℝ)+1)/n
  let d : ℝ := (n:ℝ)-m
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have ht : 0 ≤ τ := div_nonneg (by positivity) (by linarith)
  have ht' : τ ≤ 1 := (div_le_one (by linarith : (0:ℝ)<n)).mpr (by exact_mod_cast hmn)
  have hh (q : Fin (m+1)) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) : |a-ancho R q i j/d| ≤ 1 := by
    have hw := ancho_rango R q i j (by omega)
    simpa only [sub_zero] using abs_sub_le_of_le_of_le ha.1 ha.2 (div_nonneg hw.1 hd.le) ((div_le_one hd).mpr hw.2)
  have hx := cota_xi R (by omega) (u := 1) (fun q => ⟨hh q _ (rango_alfa R q hij), hh q _ (rango_alfa R q hij.symm)⟩)
  have hzx := mul_le_mul (cota_Zbar R i j hm hmn) hx (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← abs_mul] at hzx
  obtain ⟨hz1,hz2⟩ := abs_le.mp hzx
  obtain ⟨hk1,hk2⟩ := abs_le.mp (rango_kappa R r hij)
  have hber (x : ℝ) (a : 0 ≤ x ∧ x ≤ 1) : 0 ≤ x*(1-x) ∧ x*(1-x) ≤ 1 :=
    ⟨mul_nonneg a.1 (sub_nonneg.mpr a.2), mul_le_one₀ a.2 (sub_nonneg.mpr a.2) (sub_le_self _ a.1)⟩
  have h1 := hber _ (rango_alfa R r hij)
  have h2 := hber _ (rango_alfa R r hij.symm)
  have h3 := hber τ ⟨ht,ht'⟩
  change |(Vfila R r i j - _) - 2*τ*(1-τ)| ≤ _
  unfold Vfila
  apply abs_le.mpr
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

end Erdos725.Articulo1.VarianzaFila
