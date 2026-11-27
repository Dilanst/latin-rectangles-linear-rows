import Erdos725Articulo1.EscalaMenor

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Clase y tres estimaciones uniformes para todos los menores de codimensión uno o dos
[ap_menores.tex:54–88]. Los dos parámetros finales dependen sólo de M y γ. -/
theorem estabilidad_uniforme_menor {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ K₂ : ℕ, ∃ C₂ : ℝ, 0≤C₂ ∧ ∀ {k K r : ℕ}, K₂≤K → K=k+r → r≤2 →
      ∀ {D : Matrix (Fin K) (Fin K) ℝ} (f g : Fin k ↪ Fin K),
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      ∃ z y : Fin k → ℝ,
        let Q := escalarMenor D f g z y
        let b := D-U K
        let c := Q-U k
        let B := Propagador.simetrico D
        let B' := Propagador.simetrico Q
        let e := f.sumMap g
        Q ∈ doublyStochastic ℝ (Fin k) ∧ (∀ i j, Q i j≤2*M/k) ∧ ‖c‖≤1-γ/2 ∧
        (∀ i j, |c i j-b (f i) (g j)|≤C₂/(K:ℝ)^2) ∧
        (∀ i j, |(B'*(1+B')⁻¹) i j-(B*(1+B)⁻¹) (e i) (e j)|≤C₂/(K:ℝ)^2) ∧
        (∀ i j, |(cᵀ*c) j j-(bᵀ*b) (g j) (g j)|+|(c*cᵀ) i i-(b*bᵀ) (f i) (f i)|≤C₂/(K:ℝ)^2) := by
  let C := constanteEscala M γ
  let H := 8*M*C
  let A := 4*H*M+4
  let F := (1+14*Real.sqrt (2*M)/γ)*(48*M^2/γ+A*(1+7*Real.sqrt M/γ))
  let G := 2*(5*M*A+2*M^2)
  let N := max (176*M*C^2) (max (4*H) (2*A/γ))
  let C₂ := max A (max F G)
  have hM0 : 0≤M := zero_le_one.trans hM
  have hC : 0≤C := by dsimp [C,constanteEscala]; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨max 4 ⌈N⌉₊,C₂,hA.trans (le_max_left _ _),?_⟩
  intro k K r hK₂ hK hr D f g hD hu hgap
  have h4 : 4≤K := (le_max_left _ _).trans hK₂
  have hk : 0<k := by omega
  have hrk : r≤k := by omega
  have hr2 : (r:ℝ)≤2 := by exact_mod_cast hr
  have hN : N≤(K:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hK₂ : ⌈N⌉₊≤K))
  have hsize : 88*r*M*C^2≤K := by
    apply le_trans _ ((le_max_left _ _).trans hN)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hM0) (sq_nonneg C)]
  obtain ⟨z,y,hz,hy,hs,_⟩ := existe_escala_menor hk hK f g hD hM hγ hu hg hgap hsize
  have hHR : 4*r*M*C≤H := by
    dsimp [H]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hM0) hC]
  have hentry : 4*H*M+2*r≤A := by dsimp [A]; linarith
  have haux : 2*A/γ≤K := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hH4 : 4*H≤K := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hsc : 2*(4*H*M+2*r)≤K*γ := by linarith [(div_le_iff₀ hγ).mp haux]
  let Q := escalarMenor D f g z y
  obtain ⟨_,hq,hnear,hgap'⟩ := clase_menor_de_potenciales hk hK hrk f g z y hM0 hH hH4 hsc hD hu hgap
    (fun i => (hz i).trans (div_le_div_of_nonneg_right hHR (Nat.cast_nonneg K)))
    (fun j => (hy j).trans (div_le_div_of_nonneg_right hHR (Nat.cast_nonneg K))) hs
  have hqnear (i j : Fin k) : |(Q-U k) i j-(D-U K) (f i) (g j)| ≤ A/(K:ℝ)^2 :=
    (hnear i j).trans (div_le_div_of_nonneg_right hentry (sq_nonneg _))
  refine ⟨z,y,hs,hq,hgap',fun i j => (hqnear i j).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_,?_⟩
  · intro i j
    apply (cambio_propagador_menor hk hK f g hM hγ hg hA hD hs hu hq hgap hgap' hqnear i j).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply le_trans _ (show F≤C₂ from (le_max_left F G).trans (le_max_right _ _))
    dsimp [F]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add _ le_rfl
    apply div_le_div_of_nonneg_right _ hγ.le
    nlinarith only [mul_le_mul_of_nonneg_right hr2 (sq_nonneg M)]
  · intro i j
    apply (cambio_diagonales_menor hk hK hrk f g hM hA hD hs hu hq hqnear i j).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply le_trans _ (show G≤C₂ from (le_max_right F G).trans (le_max_right _ _))
    dsimp [G]
    nlinarith only [mul_le_mul_of_nonneg_right hr2 (sq_nonneg M)]

end Erdos725.Articulo1

