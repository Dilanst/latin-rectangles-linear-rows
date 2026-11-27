import Erdos725Articulo1.TransporteAccion

open Matrix Finset
namespace Erdos725.Articulo1

noncomputable def constanteAccionH7 (C γ : ℝ) :=
  let T := tasaMenor C γ
  8*T^3+C*T^2+T*constanteEstabilidadP C γ/2+4*C*constanteGreen C γ

theorem resto_accion_insercion {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ k0 : ℕ, ∀ k : ℕ,k0≤k → ∀ (w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ),
    PuntoTorre w p → (∀ i j,p i j≤C/(k+1:ℕ)) →
    (∀ z,γ*(∑ i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
    ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
    PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
    let P := p.submatrix e.1.succAbove e.2.succAbove
    let β := potencialGreen p e
    |sumaCeldas (fun i j => valorDualRel (P i j) (q i j))+
      fronteraH7 e.1 e.2 (fun j => pesoTorre (p e.1 j)*β (.inr j)) (fun i => pesoTorre (p i e.2)*β (.inl i))/2|
      ≤ constanteAccionH7 C γ/((k+1:ℕ):ℝ)^2 := by
  obtain ⟨k1,h1⟩ := estabilidad_marginal_menor hC hg
  obtain ⟨k2,h2⟩ := estabilidad_green_marginal hC hg
  obtain ⟨k3,h3⟩ := exists_nat_ge (8*C+2*tasaMenor C γ)
  refine ⟨max (max k1 k2) k3,?_⟩
  intro k hk w p hp hm hgap e q hq
  obtain ⟨hk12,hk3⟩ := max_le_iff.mp hk
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk12
  obtain ⟨hG,_,_,hA,hT,_⟩ := tasas_insercion_positivas hC hg
  obtain ⟨q',_,huniq,hq',_⟩ := h1 k hk1 w p hp hm hgap e
  obtain rfl := huniq q hq
  let N := ((k+1:ℕ):ℝ)
  have hn : 0<N := by unfold N; positivity
  have hsize : 8*C+2*tasaMenor C γ≤N := h3.trans (by unfold N; exact_mod_cast hk3.trans (Nat.le_succ k))
  have hc : 8*C≤N := by linarith
  have ht : 2*tasaMenor C γ≤N := by linarith
  have hgr := green_torre_entrada (Nat.zero_lt_succ k) hp.1 hC hg hc hm hgap
  have habs := (h2 k hk2 w p hp hm hgap e q hq).1
  have h := resto_dual_menor_masa p q e hp.1 hq.1 hm ((div_le_iff₀ hn).mpr (by linarith))
    (div_nonneg hG hn.le) (div_nonneg hT hn.le) ((div_le_iff₀ hn).mpr (by linarith only [ht]))
    (div_nonneg hA (sq_nonneg N)) hgr (fun i j => (habs i j).trans_eq (mul_comm _ _)) hq'
  apply h.trans_eq
  dsimp only [constanteAccionH7]
  change N*(8*(_/N)^3+(C/N)*(_/N)^2+(_/N)*(_/N^2)/2)+4*(C/N)*(_/N)=_/N^2
  field_simp [hn.ne']

end Erdos725.Articulo1
