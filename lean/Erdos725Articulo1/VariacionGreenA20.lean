import Erdos725Articulo1.PrecisionesFisicasA20
import Erdos725Articulo1.H8Estabilidad
import Erdos725Articulo1.ResiduoWardH7

open Finset Matrix

namespace Erdos725.Articulo1

theorem variacion_green_A20 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      PuntoTorre w p → (∀ i j,p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1)×Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q → ∀ a : Fin k×Fin k,
      let N := ((k+1:ℕ):ℝ)
      let G := constanteGreen C γ
      let A := tasaGreenMenor C γ
      |∑ b : Fin k×Fin k,pesoTorre (valorSitio p (retenida e b))*errorWard p (retenida e b)*
        (greenCasillas q a b-greenCasillas p (retenida e a) (retenida e b))|≤
        ((14/3)*A*(4*G+5*C))/N^2 := by
  let G := constanteGreen C γ
  let A := tasaGreenMenor C γ
  obtain ⟨hG0,_,_,_,_,hA⟩ := tasas_insercion_positivas hC hg
  obtain ⟨K₁,H₁⟩ := estabilidad_green_marginal hC hg
  obtain ⟨K₂,H₂⟩ := exists_nat_ge (41*C+40*G)
  refine ⟨max K₁ K₂,?_⟩
  intro k hk w p hp hm hgap e q hq a
  let N := ((k+1:ℕ):ℝ)
  let x := fun b => valorSitio p (retenida e b)
  let τ := fun b => pesoTorre (x b)
  have hN : 0<N := by dsimp [N]; positivity
  have hkn : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hbig : 41*C+40*G≤(k:ℝ) := H₂.trans (by exact_mod_cast (le_max_right K₁ K₂).trans hk)
  change 0≤G at hG0
  have hsmall : C/N≤1/41 := (div_le_iff₀ hN).mpr (by linarith)
  have hgreen := green_torre_entrada (Nat.zero_lt_succ _) hp.1 hC hg (show 8*C≤N by linarith) hm hgap
  have hgs : 4*(G/N)≤1/10 := by rw [←mul_div_assoc,div_le_iff₀ hN]; linarith
  obtain ⟨_,hline,_,_⟩ := H₁ k ((le_max_left K₁ K₂).trans hk) w p hp hm hgap e q hq
  have h0 := (mem_doublyStochastic_iff_sum.mp hp.1).1
  have hτ (b : Fin k×Fin k) := peso_y_exceso_H7 (h0 (e.1.succAbove b.1) (e.2.succAbove b.2))
    (hm _ _) (hsmall.trans (by norm_num))
  have ht (b) : 0≤τ b := by
    have h := (hτ b).1
    change 0≤pesoTorre (p (e.1.succAbove b.1) (e.2.succAbove b.2))
    linarith only [h,h0 (e.1.succAbove b.1) (e.2.succAbove b.2)]
  have hε (b : Fin k×Fin k) : |errorWard p (retenida e b)|≤(4*G+5*C)/N := by
    let f := retenida e b
    have hdiag := green_casillas_coincidencias hgreen f f
    have hd : |greenCasillas p f f-2|≤4*(G/N) := by norm_num [coincidencias,G,N] at hdiag ⊢; exact hdiag
    have h := (epsilon_H7 (h0 f.1 f.2) (hm f.1 f.2) hsmall hd hgs).2
    exact h.trans_eq (by change 4*(G/N)+5*(C/N)=(4*G+5*C)/N; ring)
  have hrow (i : Fin k) : (∑j,p (e.1.succAbove i) (e.2.succAbove j))≤1 := by
    have h := Fin.sum_univ_succAbove (p (e.1.succAbove i)) e.2
    rw [(mem_doublyStochastic_iff_sum.mp hp.1).2.1] at h
    linarith only [h,h0 (e.1.succAbove i) e.2]
  have hsum : (∑b : Fin k×Fin k,x b)≤N := by
    simp only [Fintype.sum_prod_type,x,valorSitio,retenida]
    exact (sum_le_sum (s:=univ) (fun i _=>hrow i)).trans (by simpa using hkn)
  have hwt : (∑b,τ b)≤(7/6)*N := by
    apply (sum_le_sum (fun b _ => (hτ b).2.2.1)).trans
    change (∑b,(7/6)*x b)≤_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  apply coste_green_en_ward τ _ _ _ hN hA (show 0≤4*G+5*C by positivity) ht hwt hε
  intro b
  exact (cambio_casillas_desde_lineas p q e hline a b).trans_eq (by change 4*(A/N^2)=4*A/N^2; ring)

end Erdos725.Articulo1
