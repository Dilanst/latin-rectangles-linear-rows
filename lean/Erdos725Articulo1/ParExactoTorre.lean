import Erdos725Articulo1.ComposicionFisicaH8

open Finset Matrix
namespace Erdos725.Articulo1

theorem permanente_pos_de_punto {n : ℕ} {w p : Matrix (Fin n) (Fin n) ℝ} (hp : PuntoTorre w p) :
    0<w.permanent := by
  have hn (i j : Fin n) : 0≤w i j := by
    by_cases h : 0<w i j
    · exact h.le
    · exact ((soporte_punto w p hp (i,j)).2 h).1.ge
  have hh := permanente_biestocastico_pos hp.1
  change 0<∑ σ : Equiv.Perm (Fin n), ∏ i, p (σ i) i at hh
  have hex : ∃ σ : Equiv.Perm (Fin n), 0<∏ i, p (σ i) i := by
    by_contra! h
    exact (not_le.mpr hh) (sum_nonpos fun σ _ => h σ)
  obtain ⟨σ,hσ⟩ := hex
  apply sum_pos' (fun π _ => prod_nonneg fun i _ => hn (π i) i) ⟨σ,mem_univ _,?_⟩
  apply prod_pos
  intro i _
  apply (soporte_punto w p hp (σ i,i)).1.mpr
  change 0<p (σ i) i
  by_contra! h
  have hz := le_antisymm h (nonneg_of_mem_doublyStochastic hp.1)
  have hq := prod_eq_zero (f:=fun j => p (σ j) j) (mem_univ i) hz
  linarith

theorem cociente_por_error_torre {n m : ℕ} (a : ℝ) (w p : Matrix (Fin n) (Fin n) ℝ)
    (v q : Matrix (Fin m) (Fin m) ℝ) (hp : PuntoTorre w p) (hq : PuntoTorre v q) :
    a*v.permanent/w.permanent=factorPredictor a w p v q*Real.exp (errorTorre v q-errorTorre w p) := by
  rw [factorPredictor,mul_assoc,← Real.exp_add,errorTorre,errorTorre,
    show predictorTorre v q-predictorTorre w p+
      (Real.log v.permanent-predictorTorre v q-(Real.log w.permanent-predictorTorre w p))=
      Real.log v.permanent-Real.log w.permanent by ring,Real.exp_sub,
      Real.exp_log (permanente_pos_de_punto hq),Real.exp_log (permanente_pos_de_punto hp)]
  ring

theorem par_exacto_desde_incremento {n m : ℕ} (a : ℝ) (w p : Matrix (Fin n) (Fin n) ℝ)
    (v q : Matrix (Fin m) (Fin m) ℝ) (hp : PuntoTorre w p) (hq : PuntoTorre v q)
    {L A B D N : ℝ} (hN : 1≤N) (hA : 0≤A) (hB : 0≤B) (hs : D≤N^2)
    (hL : |L|≤B/N^2) (hpred : |factorPredictor a w p v q-L|≤A/N^4)
    (hinc : |errorTorre v q-errorTorre w p|≤D/N^2) :
    |a*v.permanent/w.permanent-L|≤(A+2*D*(A+B))/N^4 := by
  let P := factorPredictor a w p v q
  let r := errorTorre v q-errorTorre w p
  have hn : 0<N := zero_lt_one.trans_le hN
  have hs1 : 1≤N^2 := by nlinarith [sq_nonneg (N-1)]
  have hs2 : N^2≤N^4 := by nlinarith only [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hs1)]
  have hp' : |P|≤(A+B)/N^2 := by
    have h := abs_sub_le P L 0
    simp only [sub_zero] at h
    exact h.trans ((add_le_add (hpred.trans (div_le_div_of_nonneg_left hA (sq_pos_of_pos hn) hs2)) hL).trans_eq
      (add_div A B (N^2)).symm)
  have hr : |r|≤1 := hinc.trans ((div_le_one (sq_pos_of_pos hn)).mpr hs)
  have he : |Real.exp r-1|≤2*(D/N^2) := (Real.abs_exp_sub_one_le hr).trans
    (mul_le_mul_of_nonneg_left hinc (by norm_num))
  rw [cociente_por_error_torre a w p v q hp hq]
  change |P*Real.exp r-L|≤_
  rw [show P*Real.exp r-L=(P-L)+P*(Real.exp r-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add hpred (mul_le_mul hp' he (abs_nonneg _) (by positivity))).trans_eq (by ring)

end Erdos725.Articulo1
