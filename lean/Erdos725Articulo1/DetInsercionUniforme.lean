import Erdos725Articulo1.RestoDetInsercion
import Erdos725Articulo1.HijoGreen

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

/-- Término E_L3 del predictor en los puntos físicos del padre y de su menor.
El umbral y la constante son comunes a la clase de la máscara y a toda casilla retirada
[parte_04.tex:20–24,60–65,84–94]. -/
theorem resto_determinante_insercion {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ, PuntoTorre w p →
      (∀ i j, p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
      |errorLogSchur p e q|≤constanteLogSchur C (tasaMenor C γ) γ/((k+1:ℕ):ℝ)^2 := by
  let T := tasaMenor C γ
  let L := 10*C*T+34*C^2+2
  have hT : 0≤T := (tasas_insercion_positivas hC hg).2.2.2.2.1
  have hL : 0≤L := by dsimp [L]; positivity
  have hpos : 0≤4*L/γ := by positivity
  obtain ⟨k₁,h₁⟩ := estabilidad_green_marginal hC hg
  obtain ⟨k₂,h₂⟩ := exists_nat_ge (1+16*C+T+4*L/γ)
  refine ⟨max k₁ k₂,?_⟩
  intro k hk w p hp hm hgap e q hq
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk
  have hsize : 1+16*C+T+4*L/γ≤(k:ℝ) := h₂.trans (by exact_mod_cast hk2)
  have hkR : 0<(k:ℝ) := by linarith
  have hk' : 0<k := by exact_mod_cast hkR
  have hTsmall : T≤((k+1:ℕ):ℝ) := by push_cast; linarith
  have hCsmall : 16*C≤((k+1:ℕ):ℝ) := by push_cast; linarith
  have hLsmall : 4*L≤γ*((k+1:ℕ):ℝ) := by
    rw [mul_comm γ,← div_le_iff₀ hg]; push_cast; linarith
  exact error_log_schur_menor hk' p q e hp.1 hq.1 hC hT hg hCsmall hTsmall hLsmall hm
    (h₁ k hk1 w p hp hm hgap e q hq).1 hgap

end Erdos725.Articulo1

