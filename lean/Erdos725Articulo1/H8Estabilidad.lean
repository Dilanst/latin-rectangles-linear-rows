import Erdos725Articulo1.DatosWardHijo

open Finset Matrix
namespace Erdos725.Articulo1

theorem estabilidad_correccion_menor {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ k0 : ℕ, ∃ D : ℝ, 0≤D ∧ ∀ k : ℕ, k0≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      PuntoTorre w p → (∀ i j, p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q → ∀ a : Fin k × Fin k,
      |correccionWard q a-correccionWard p (retenida e a)|≤D/((k+1:ℕ):ℝ)^2 := by
  let S := tasaMenor C γ
  let G := constanteGreen C γ
  let L := tasaGreenMenor C γ
  let B := mayoranteWardHijo C S G L
  obtain ⟨hG,_,_,_,hS,hL⟩ := tasas_insercion_positivas hC hg
  have hB : 0≤B := by dsimp only [B,mayoranteWardHijo,S,G,L]; positivity
  obtain ⟨k₁,hk₁⟩ := estabilidad_green_marginal hC hg
  obtain ⟨k₂,hk₂⟩ := exists_nat_ge (16*C+4*G+S)
  refine ⟨max k₁ k₂,constanteCambioWard B,by dsimp [constanteCambioWard]; positivity,?_⟩
  intro k hk w p hp hm hgap e q hq a
  have hh : 16*C+4*G+S≤(k:ℝ) := hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans hk)
  have hkN : (k:ℝ)≤((k+1:ℕ):ℝ) := by push_cast; linarith
  have hG' : 0≤G := hG
  have hS' : 0≤S := hS
  obtain ⟨hcl,hgc,_⟩ := hk₁ k ((le_max_left k₁ k₂).trans hk) w p hp hm hgap e q hq
  have hgp := green_torre_entrada (Nat.zero_lt_succ k) hp.1 hC hg (by linarith) hm hgap
  apply cambio_ward_desde_datos p q e hB _ a
  exact datos_cambio_ward p q e hp.1 hq.1 hC hS' hG' hL hm (by linarith) (by linarith)
    (by linarith) (fun a => hcl a.1 a.2) hgp hgc

end Erdos725.Articulo1
