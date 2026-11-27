import Erdos725Articulo1.ValorWickFisico
import Erdos725Articulo1.BaseFisicaF3

open Finset Matrix PowerSeries
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

/-- Proposición (F3) con el término de exceso dos truncado a la altura del apéndice,
y la estimación uniforme de segundo orden que interviene en la media gamma. -/
theorem F3_clase {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖≤1-γ →
      ∀ σ : Fin K→ℝ, (∀ z : ℂ, raizEspectral σ z^2 =
        (1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) →
      (∀ i, 0≤σ i ∧ σ i≤1-γ) →
      ∀ s : ℝ, |s-1|≤γ/4 →
        let N := corteF3 (1+γ/4) (cotaEspectralCola M γ) K
        let W := (interpolantePolar (D-U K) σ s).re
        let E := sumaInicial (claseExceso (fun i j => X*nucleoEscalado (D-U K) s i j) 2) N
        |W-1-(coefFisico D s).re/K+cubicaDiagonal (covFisica D s)-E| ≤ 28*(lambdaF3 M γ)^3/(K:ℝ)^3 ∧
        |W-(1+(coefFisico D s).re/K)| ≤ constanteF3 M γ/(K:ℝ)^2 := by
  let r := 1+γ/4
  let L := lambdaF3 M γ
  let c := cotaEspectralCola M γ
  let d := (Propagador.radio γ)^2*M/2
  have hM0 : 0<M := by linarith
  have hr : 1<r := by dsimp [r]; linarith
  have hr0 : 0≤r := by linarith
  have hc : 0≤c := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    dsimp [Propagador.radio]
    nlinarith only [hγ,mul_nonneg (sq_nonneg γ) (show 0≤γ+7 by linarith)]
  have hL : 0<L := by dsimp [L,lambdaF3]; positivity
  obtain ⟨K0,hK0⟩ := umbral_corte_F3 (d:=d) hr hc hL (show 0<4/γ by positivity)
  refine ⟨K0,?_⟩
  intro K hK0' D hD he hgap σ hdet hσ s hs
  obtain ⟨hK,hN,hsmall,ht⟩ := hK0 K hK0'
  have hn : (K:ℝ)≠0 := by exact_mod_cast hK.ne'
  have hs' := abs_le.mp hs
  have hs0 : 0<s := by linarith
  have hsr : s≤r := by dsimp [r]; linarith
  have hsrad : r*|s|≤Propagador.radio γ := by
    rw [abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_left hsr hr0).trans_eq (by dsimp [r,Propagador.radio]; ring)
  have hmay := mayorada_propagador_escalado hK hD hM hγ he hg hgap hr0 hsrad
  have hev := evalua_propagador_escalado (D-U K) s hr.le hmay
  have hval (i j) : Evalua (X*nucleoEscalado (D-U K) s i j) (covFisica D s i j) := hev i j
  have h1 := valor_exceso_uno _ _ hval (simetria_propagador_escalado (D-U K) s)
  have h1' : valorSerie (claseExceso (fun i j => X*nucleoEscalado (D-U K) s i j) 1) =
      baseExceso (covFisica D s)-cubicaDiagonal (covFisica D s) := by
    simpa [baseExceso,cubicaDiagonal] using h1
  have hcl := mayorada_clase_escalada hK hD hM hγ he hg hgap hr0 hsrad
  have hcard : Fintype.card (Fin K ⊕ Fin K) = 2*K := by simp; omega
  have hrest := F3_desde_cotas hK hcard hN (nucleoEscalado (D-U K) s) (covFisica D s) hr.le hL.le hsmall
    hcl h1' (fun i => (hval i i).cota (hmay i i) hr.le)
    (resto_wick_escalado D hK hD hγ he hgap hs0 hsr _) ht
  obtain ⟨_,hrow,hcol⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hrow' (i) : ∑ j, (D-U K) i j=0 := by simp [U,sum_sub_distrib,hrow,hn]
  have hcol' (j) : ∑ i, (D-U K) i j=0 := by simp [U,sum_sub_distrib,hcol,hn]
  dsimp only at hrest
  rw [valor_wick_espectral _ σ hdet hrow' hcol' hγ hs0 hsr hσ,base_exceso_fisico hK] at hrest
  exact hrest

theorem restoW_clase {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ K0 : ℕ, ∃ A0 : ℝ, 0≤A0 ∧ ∀ K : ℕ, K0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖≤1-γ →
      ∀ σ : Fin K→ℝ, (∀ z : ℂ, raizEspectral σ z^2 =
        (1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) →
      (∀ i, 0≤σ i ∧ σ i≤1-γ) →
      ∀ s : ℝ, |s-1|≤γ/4 → |(interpolantePolar (D-U K) σ s).re-(1+(coefFisico D s).re/K)| ≤ A0/(K:ℝ)^2 := by
  obtain ⟨K0,h⟩ := F3_clase hM hγ hg
  have hM0 : 0<M := by linarith
  refine ⟨K0,constanteF3 M γ,by dsimp [constanteF3,lambdaF3]; positivity,?_⟩
  intro K hK D hD he hgap σ hdet hσ s hs
  exact (h K hK D hD he hgap σ hdet hσ s hs).2

end Erdos725.Articulo1.Diagramas
