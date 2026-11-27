import Erdos725Articulo1.InsercionFisicaH7
import Erdos725Articulo1.RamaFisicaTorre

open Finset Matrix Filter
open scoped Topology

namespace Erdos725.Articulo1

/-- H.7 en la rama física del predictor. La derivada respecto al logaritmo del peso
se compara con el factor evaluado en el único punto estacionario del menor. -/
theorem insercion_derivada_H7 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∃ R D : ℝ, 0≤R ∧ 0≤D ∧ ∀ k : ℕ, K≤k →
    ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ, PuntoTorre w p →
    (∀i j,p i j≤C/(k+1:ℕ)) →
    (∀ z,γ*(∑ i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
    ∀ e : Fin (k+1) × Fin (k+1),
    let u := w.submatrix e.1.succAbove e.2.succAbove
    let v (t : ℝ) := Matrix.of fun i j => w i j*Real.exp (t*(if (i,j)=e then 1 else 0))
    ∃ q : Matrix (Fin k) (Fin k) ℝ, PuntoTorre u q ∧ (∀ q', PuntoTorre u q' → q'=q) ∧
    ∃ s : ℝ → Matrix (Fin (k+1)) (Fin (k+1)) ℝ, s 0=p ∧ (∀ᶠ t in 𝓝 0,PuntoTorre (v t) (s t)) ∧
    ∃ r : ℝ, let F t := predictorTorre (v t) (s t)
      HasDerivAt F (p e.1 e.2*(1+correccionWard p e)) 0 ∧
      factorPredictor (w e.1 e.2) w p u q=deriv F 0*Real.exp r ∧ |r|≤R/((k+1:ℕ):ℝ)^2 ∧
      |correccionWard p e|≤D/(k+1:ℕ) := by
  obtain ⟨k1,R,D,hR,hD,h1⟩ := insercion_fisica_todas_H7 hC hg
  obtain ⟨k2,h2⟩ := estabilidad_marginal_menor hC hg
  obtain ⟨k3,h3⟩ := exists_nat_ge (8*C)
  refine ⟨max (max k1 k2) k3,R,D,hR,hD,?_⟩
  intro k hk w p hp hm hgap e
  obtain ⟨hk12,hk3⟩ := max_le_iff.mp hk
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk12
  have hs : 8*C≤((k+1:ℕ):ℝ) := h3.trans (by exact_mod_cast hk3.trans (Nat.le_succ k))
  have he (i j) : p i j≤1/8 := (hm i j).trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [hs]))
  have hdet := isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hg hgap).ne'
  obtain ⟨q,hq,hunique,_,_⟩ := h2 k hk2 w p hp hm hgap e
  obtain ⟨s,hs₀,hnear,hder⟩ := rama_fisica_del_predictor w p e hp he hdet
  obtain ⟨r,hfac,hr,hward⟩ := h1 k hk1 w p hp hm hgap e q hq
  exact ⟨q,hq,hunique,s,hs₀,hnear,r,hder,hder.deriv.symm ▸ hfac,hr,hward⟩

end Erdos725.Articulo1
