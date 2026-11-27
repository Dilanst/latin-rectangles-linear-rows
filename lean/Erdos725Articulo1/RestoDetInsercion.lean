import Erdos725Articulo1.FrobeniusSchur

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

noncomputable def errorLogSchur {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ) :=
  let D := p.map pesoTorre
  let W := perturbacionSchur p e q
  let i := indiceRetenido e.1 e.2
  (-(Real.log (1-inversaSchur D e.1 e.2*W).det)/2-(((greenTorre p).submatrix i i)*W).trace/2)

/-- Resto E_L3 con el factor exacto 1/(2γ²) de la Tabla 1 [parte_04.tex:84–94]. -/
theorem error_log_schur_frobenius {k : ℕ} (hk : 0<k)
    (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1))
    (hA : IsUnit (bloqueMarcado (p.map pesoTorre) e.1 e.2).det) {γ : ℝ} (hg : 0<γ)
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (hW : ‖perturbacionSchur p e q‖≤γ/2) :
    |errorLogSchur p e q|≤energiaFrobenius (perturbacionSchur p e q)/(2*γ^2) := by
  haveI : NeZero k := ⟨hk.ne'⟩
  let D := p.map pesoTorre
  let W := perturbacionSchur p e q
  let P := inversaSchur D e.1 e.2
  have hG := isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hg hgap).ne'
  have hP : ‖P‖≤1/γ := norma_green_schur hk D e.1 e.2 hA hg hgap
  have hY : ‖P*W‖≤1/2 := (Matrix.l2_opNorm_mul P W).trans
    ((mul_le_mul hP hW (norm_nonneg _) (by positivity)).trans_eq (by field_simp))
  have hf : energiaFrobenius (P*W)≤(1/γ)^2*energiaFrobenius W := (frobenius_producto_izquierdo P W).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hP 2) (energia_frobenius_no_neg _))
  have ht := traza_green_schur hk D e.1 e.2 hA hG (q.map pesoTorre)
  change (P*W).trace=(((greenTorre p).submatrix (indiceRetenido e.1 e.2) (indiceRetenido e.1 e.2))*W).trace at ht
  change |-(Real.log (1-P*W).det)/2-_/2|≤_
  rw [← ht,show -(Real.log (1-P*W).det)/2-(P*W).trace/2= -(Real.log (1-P*W).det+(P*W).trace)/2 by ring,
    abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ ((1/γ)^2*energiaFrobenius W)/2 := div_le_div_of_nonneg_right ((resto_logdet_frobenius _ hY).trans hf) (by norm_num)
    _ = _ := by ring

noncomputable def constanteLogSchur (C T γ : ℝ) := 2*(10*C*T+34*C^2+2)^2/γ^2

/-- Resto físico explícito de orden k⁻² desde las masas del hijo y la brecha del padre.
La constante de Frobenius emplea una cota uniforme por entradas [parte_04.tex:60–65,84–94]. -/
theorem error_log_schur_menor {k : ℕ} (hk : 0<k)
    (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1))
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (hq : q∈doublyStochastic ℝ (Fin k))
    {C T γ : ℝ} (hC : 0≤C) (hT : 0≤T) (hg : 0<γ) (hsmall : 16*C≤(k+1:ℕ)) (ht : T≤(k+1:ℕ))
    (hsize : 4*(10*C*T+34*C^2+2)≤γ*(k+1:ℕ)) (hm : ∀ i j, p i j≤C/(k+1:ℕ))
    (hcl : ∀ i j, |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤(T/(k+1:ℕ))*p (e.1.succAbove i) (e.2.succAbove j))
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) :
    |errorLogSchur p e q|≤constanteLogSchur C T γ/((k+1:ℕ):ℝ)^2 := by
  let N : ℝ := (k+1:ℕ)
  let L := 10*C*T+34*C^2+2
  have hN : 0<N := by dsimp [N]; positivity
  obtain ⟨hF,hW⟩ := frobenius_perturbacion_schur hk p q e hp hq hC hT hsmall ht hm hcl
  have h16 : C/N≤1/16 := (div_le_iff₀ hN).mpr (by linarith only [hsmall])
  have hA := isUnit_iff_ne_zero.mpr (bloque_marcado_pos hp
    (fun i j => (hm i j).trans_lt (h16.trans_lt (by norm_num))) e.1 e.2
    ((hm _ _).trans (h16.trans (by norm_num)))).ne'
  have hw : 2*L/N≤γ/2 := (div_le_iff₀ hN).mpr (by linarith only [hsize])
  exact (error_log_schur_frobenius hk p q e hA hg hgap (hW.trans hw)).trans
    ((div_le_div_of_nonneg_right hF (by positivity : 0≤2*γ^2)).trans_eq (by dsimp [constanteLogSchur]; ring))

end Erdos725.Articulo1

