import Erdos725Articulo1.NormaWick
import Erdos725Articulo1.SeriePropagador

open Finset Matrix PowerSeries
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

noncomputable def potenciasFormales {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι (PowerSeries ℝ) :=
  Matrix.of (fun i j => PowerSeries.mk (fun m => (A^m) i j))

private theorem coef_accion {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (F : Matrix ι ι (PowerSeries ℝ)) (r : ℕ) (i j : ι) :
    coeff r ((A.map (C : ℝ →+* PowerSeries ℝ)*F) i j) =
      ∑ t, A i t*coeff r (F t j) := by
  simp only [Matrix.mul_apply,map_sum,Matrix.map_apply,coeff_C_mul]

theorem inversa_formal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (1-(PowerSeries.X : PowerSeries ℝ) • A.map (C : ℝ →+* PowerSeries ℝ))⁻¹ = potenciasFormales A := by
  apply Matrix.inv_eq_right_inv
  rw [sub_mul,one_mul,Matrix.smul_mul,sub_eq_iff_eq_add]
  ext i j m
  cases m with
  | zero =>
    simp [potenciasFormales,Matrix.one_apply]
  | succ r =>
    simp only [Matrix.add_apply,map_add,Matrix.smul_apply,smul_eq_mul,coeff_succ_X_mul]
    have hid : coeff (r+1) ((1:Matrix ι ι (PowerSeries ℝ)) i j)=0 := by
      by_cases e : i=j <;> simp [Matrix.one_apply,e,coeff_one]
    rw [hid,zero_add,coef_accion]
    simp [potenciasFormales,pow_succ',Matrix.mul_apply]

set_option maxRecDepth 2048 in
/-- Coeficientes exactos de la covarianza cuyo término constante es cero. -/
theorem coef_covarianza {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n ⊕ Fin n) (r : ℕ) :
    coeff (r+1) ((sigmaFormal b*(1+sigmaFormal b)⁻¹) i j) = (-1:ℝ)^r*(bloque b^(r+1)) i j := by
  let A := bloque b
  have hab : (bloque (b.map (C : ℝ →+* PowerSeries ℝ))) = A.map C := by
    ext a a'; cases a <;> cases a' <;> simp [A,bloque]
  have hh : 1+sigmaFormal b = 1-(PowerSeries.X : PowerSeries ℝ) • (-A).map C := by
    have hn : (-A).map (C : ℝ →+* PowerSeries ℝ) = -(A.map C) := by ext i j; simp
    rw [sigmaFormal,hab,hn,smul_neg,sub_neg_eq_add]
  rw [hh,inversa_formal,sigmaFormal,hab,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,coeff_succ_X_mul,coef_accion]
  simp only [potenciasFormales,Matrix.of_apply,coeff_mk]
  change (∑ t, A i t * (((-A)^r) t j)) = _
  rw [show (-A)^r = (-1:ℝ)^r • A^r by rw [← smul_pow,neg_one_smul]]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [pow_succ',Matrix.mul_apply,mul_sum]
  apply sum_congr rfl; intro t _; dsimp [A]; ring

/-- Las mismas constantes controlan la suma de los coeficientes de la covarianza formal. -/
theorem mayorada_covarianza {n : ℕ} (hn : 0<n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (h : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ) (i j : Fin n ⊕ Fin n) :
    let S := sigmaFormal (Q-U n)
    Mayorada (Propagador.radio γ) ((S*(1+S)⁻¹) i j) ((12*M/γ)/n) := by
  let b := Q-U n
  let S := sigmaFormal b
  let f := (S*(1+S)⁻¹) i j
  have h0 : coeff 0 f=0 := by
    simp [f,S,sigmaFormal,Matrix.smul_apply,smul_eq_mul]
  have hh m : pesoCoef (Propagador.radio γ) f (m+1) =
      (Propagador.radio γ)^(m+1)*|(Propagador.simetrico Q^(m+1)) i j| := by
    simp [pesoCoef,f,S,coef_covarianza,abs_mul,abs_pow,b,Propagador.simetrico,bloque]
  have htail := (Propagador.mayorante_entrada hn hQ hM hγ h hg hgap i j).1
  have h2 : Summable (fun m : ℕ => pesoCoef (Propagador.radio γ) f (m+2)) := by
    simpa only [hh] using htail
  have hs := (summable_nat_add_iff 2).mp h2
  refine ⟨hs,?_⟩
  change (∑' m, pesoCoef (Propagador.radio γ) f m) ≤ _
  have he : (∑' m : ℕ, pesoCoef (Propagador.radio γ) f m) = Propagador.mayorante Q γ i j := by
    rw [hs.tsum_eq_zero_add,(summable_nat_add_iff 1 |>.mpr hs).tsum_eq_zero_add]
    simp only [show pesoCoef (Propagador.radio γ) f 0 = 0 by simp [pesoCoef,h0],zero_add,hh,pow_one]
    rfl
  have hle := (Propagador.mayorante_entrada hn hQ hM hγ h hg hgap i j).2
  rw [← he] at hle
  convert hle using 1
  ring

end Erdos725.Articulo1.Diagramas
