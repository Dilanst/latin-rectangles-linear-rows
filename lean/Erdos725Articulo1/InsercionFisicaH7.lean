import Erdos725Articulo1.PredictorFisicoH7
import Erdos725Articulo1.WardFisicaH7
import Erdos725Articulo1.ParPredictor

open Finset Matrix
namespace Erdos725.Articulo1

/-- H.7. Factor predictor de una casilla y su corrección de Ward. La constante
y el umbral dependen únicamente de la cota de entrada y la brecha del padre.
Las casillas de peso cero también satisfacen la identidad. -/
theorem insercion_fisica_todas_H7 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∃ R D : ℝ, 0≤R ∧ 0≤D ∧ ∀ k : ℕ, K≤k →
    ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ, PuntoTorre w p →
    (∀i j,p i j≤C/(k+1:ℕ)) →
    (∀ z,γ*(∑i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
    ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
    PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
    ∃ r : ℝ, factorPredictor (w e.1 e.2) w p (w.submatrix e.1.succAbove e.2.succAbove) q=
      p e.1 e.2*(1+correccionWard p e)*Real.exp r ∧ |r|≤R/((k+1:ℕ):ℝ)^2 ∧
      |correccionWard p e|≤D/(k+1:ℕ) := by
  let g := constanteGreen C γ
  let A := constanteEstabilidadP C γ
  let D := (12*C+8*g)*(4*C+8*C*g+1)
  let J := constanteLogSchur C (tasaMenor C γ) γ
  let U := (23/3)*C^2+(8/3)*C*g+constanteAccionH7 C γ+(36/5)*C^2+
    coste_C_H7 C (4*g) A+J+coste_E_H7 C (4*g) A/2+coste_F_H7 C g D
  let R := max 0 U
  obtain ⟨hgr,_,_,hAr,_,_⟩ := tasas_insercion_positivas hC hg
  have hgr' : 0≤g := hgr
  have hAr' : 0≤A := hAr
  have hD : 0≤D := by dsimp only [D]; positivity
  have hR : 0≤R := le_max_left .. 
  obtain ⟨k1,h1⟩ := resto_accion_insercion hC hg
  obtain ⟨k2,h2⟩ := resto_determinante_insercion hC hg
  obtain ⟨k3,h3⟩ := estabilidad_marginal_menor hC hg
  obtain ⟨k4,h4⟩ := estabilidad_green_marginal hC hg
  obtain ⟨k5,h5⟩ := exists_nat_ge (1+41*C+40*g+2*D+A)
  refine ⟨max (max (max (max k1 k2) k3) k4) k5,R,D,hR,hD,?_⟩
  intro k hk w p hp hm hgap e q hq
  obtain ⟨hk4,hk5⟩ := max_le_iff.mp hk
  obtain ⟨hk3,hk4⟩ := max_le_iff.mp hk4
  obtain ⟨hk2,hk3⟩ := max_le_iff.mp hk3
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk2
  let N := (k:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hs : 1+41*C+40*g+2*D+A≤(k:ℝ) := h5.trans (by exact_mod_cast hk5)
  have hk0 : 0<k := by
    have hh : 0<(k:ℝ) := by linarith only [hs,hC,hgr',hD,hAr']
    exact_mod_cast hh
  have hc8 : 8*C≤N := by dsimp only [N];linarith only [hs,hgr',hC,hD,hAr']
  have hc41 : C/N≤1/41 := (div_le_iff₀ hN).mpr (by dsimp only [N];linarith only [hs,hgr',hD,hAr'])
  have hgs : 4*(g/N)≤1/10 := by rw [←mul_div_assoc];apply (div_le_iff₀ hN).mpr; dsimp only [N];linarith only [hs,hC,hD,hAr']
  have hds : D/N≤1/2 := (div_le_iff₀ hN).mpr (by dsimp only [N];linarith only [hs,hgr',hC,hAr'])
  have hsz : 4*g+A≤N := by dsimp only [N];linarith only [hs,hC,hgr',hD]
  have hc8' : 8*C≤((k+1:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using hc8
  have hgm := green_torre_entrada (Nat.zero_lt_succ k) hp.1 hC hg hc8' hm hgap
  have hw := cota_correccion_ward (Nat.zero_lt_succ k) hp.1 hC hg hc8' hm hgap e
  change |correccionWard p e|≤D/((k+1:ℕ):ℝ) at hw
  refine ⟨if 0<w e.1 e.2 then restoFisicoH7 w p e q else 0,?_,?_,hw⟩
  all_goals
    have hwm : |correccionWard p e|≤D/N := by simpa only [Nat.cast_add,Nat.cast_one] using hw
    obtain ⟨z,y,hzy⟩ := hp.2.2
    have hstat := hzy e.1 e.2
    have hp1 : 0<1-p e.1 e.2 := by linarith only [hp.2.1 e.1 e.2]
    by_cases hwt : 0<w e.1 e.2
  · rw [if_pos hwt]
    have hx : 0<p e.1 e.2 := pos_of_mul_pos_left (hstat.symm ▸ mul_pos hwt (Real.exp_pos _)) hp1.le
    have hward : 0<1+correccionWard p e := by linarith only [(abs_le.mp hwm).1,hds]
    let v := w.submatrix e.1.succAbove e.2.succAbove
    have hfact : predictorTorre v q-predictorTorre w p=restoFisicoH7 w p e q+
        Real.log (p e.1 e.2/w e.1 e.2)+Real.log (1+correccionWard p e) := by
      dsimp only [restoFisicoH7,v];ring
    change w e.1 e.2*Real.exp (predictorTorre v q-predictorTorre w p)=_
    rw [hfact,Real.exp_add,Real.exp_add,Real.exp_log (div_pos hx hwt),Real.exp_log hward]
    field_simp [hwt.ne']
  · rw [if_neg hwt]
    have h0 : p e.1 e.2=0 := by
      apply le_antisymm _ (nonneg_of_mem_doublyStochastic hp.1)
      exact nonpos_of_mul_nonpos_left (hstat.symm ▸ mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hwt) (Real.exp_pos _).le) hp1
    have hw0 : w e.1 e.2=0 := by simpa [h0] using hstat.symm
    simp [factorPredictor,h0,hw0]
  · rw [if_pos hwt]
    have hx : 0<p e.1 e.2 := pos_of_mul_pos_left (hstat.symm ▸ mul_pos hwt (Real.exp_pos _)) hp1.le
    have hm' : ∀i j,p i j≤C/N := by simpa only [Nat.cast_add,Nat.cast_one] using hm
    have hg' : ∀i j,|greenTorre p i j-(1 : Matrix (LineaT (k+1)) (LineaT (k+1)) ℝ) i j|≤g/N := by
      simpa only [Nat.cast_succ] using hgm
    have had : IsUnit (bloqueMarcado (p.map pesoTorre) e.1 e.2).det := isUnit_iff_ne_zero.mpr
      (bloque_marcado_pos hp.1 hp.2.1 e.1 e.2 ((hm' ..).trans (by linarith only [hc41]))).ne'
    have hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det :=
      isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hg hgap).ne'
    have hdq := (h4 k hk4 w p hp hm hgap e q hq).2.2.2
    obtain ⟨q',_,hu,hclose,_⟩ := h3 k hk3 w p hp hm hgap e
    obtain rfl := hu q hq
    have hCE := cota_CE_fisica_H7 p q e hp.1 hq.1 hC hgr' hAr' (by linarith only [hc41]:2*(C/N)≤1/8) hsz
      hm' hg' (by simpa only [Nat.cast_add,Nat.cast_one] using hclose)
    have hF := cota_F_fisica_H7 e hp.1 hC hgr' hD hc41 hgs hds hm' hg' hwm
    have hA := h1 k hk1 w p hp hm hgap e q hq
    have hA' : |perdidaAccionH7 p e q-principalAccionH7 p e|≤constanteAccionH7 C γ/N^2 := by
      rw [accion_frontera_H7 p e hdet,neg_div,sub_neg_eq_add]
      simpa only [Nat.cast_add,Nat.cast_one] using hA
    have hJ : |errorLogSchur p e q|≤J/N^2 := by simpa only [Nat.cast_add,Nat.cast_one] using h2 k hk2 w p hp hm hgap e q hq
    have hB := cota_L1_fisica_H7 hp.1 hm' (by linarith only [hc41]) e.1 e.2
    have h := cota_resto_fisico_H7 hk0 w p e q hp hq hx had hdet hdq hm' (by linarith only [hc41]) hg'
      hA' hB hCE.1 hJ hCE.2 hF
    calc
      _ ≤ _ := h
      _ = U/N^2 := by
        change (23/3)*(C/N)^2+(8/3)*(C/N)*(g/N)+constanteAccionH7 C γ/N^2+
          (36/5)*(C/N)^2+coste_C_H7 C (4*g) A/N^2+J/N^2+coste_E_H7 C (4*g) A/N^2/2+
          coste_F_H7 C g D/N^2=U/N^2
        dsimp only [U]
        field_simp [hN.ne']
      _ ≤ R/N^2 := div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg N)
      _ = _ := by simp [N]
  · rw [if_neg hwt,abs_zero]
    exact div_nonneg hR (sq_nonneg _)

/-- Versión para casillas presentes. -/
theorem insercion_fisica_H7 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∃ R D : ℝ, 0≤R ∧ 0≤D ∧ ∀ k : ℕ, K≤k →
    ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ, PuntoTorre w p →
    (∀i j,p i j≤C/(k+1:ℕ)) →
    (∀ z,γ*(∑i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
    ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
    0<w e.1 e.2 → PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
    ∃ r : ℝ, factorPredictor (w e.1 e.2) w p (w.submatrix e.1.succAbove e.2.succAbove) q=
      p e.1 e.2*(1+correccionWard p e)*Real.exp r ∧ |r|≤R/((k+1:ℕ):ℝ)^2 ∧
      |correccionWard p e|≤D/(k+1:ℕ) := by
  obtain ⟨K,R,D,hR,hD,h⟩ := insercion_fisica_todas_H7 hC hg
  exact ⟨K,R,D,hR,hD,fun k hk w p hp hm hgap e q _ hq => h k hk w p hp hm hgap e q hq⟩

end Erdos725.Articulo1
