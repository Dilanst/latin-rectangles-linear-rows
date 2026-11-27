import Erdos725Articulo1.ExpansionDelta
import Erdos725Articulo1.FormaDeltaCompleta
import Erdos725Articulo1.LemaCoefTorre

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Expansión uniforme de Δ en el punto de torres de toda matriz de la clase.
El umbral usa la construcción de A.8 por contracción [ap_delta.tex:12–16]. -/
theorem expansion_delta_uniforme {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, N≤n → ∀ D : Matrix (Fin n) (Fin n) ℝ,
      D∈doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) → ‖D-U n‖≤1-γ →
      ∃ p, PuntoTorre D p ∧ (∀ q, PuntoTorre D q → q=p) ∧
        |errorTorre D p-calE D-deltaIncidencia D/n|≤C/(n:ℝ)^2 := by
  let H := (3:ℝ)/2+7*Real.sqrt M/γ
  let A := 12*M/γ+1/4
  let B := 16*H*M
  have hM0 := zero_le_one.trans hM
  have hH : 1≤H := by dsimp [H]; linarith [show 0≤7*Real.sqrt M/γ by positivity]
  have hH0 := zero_le_one.trans hH
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  let L := 1+1024*H^2*M+32*B+4*H*(65014*B^2)
  obtain ⟨N,hN⟩ := exists_nat_ge L
  have hC : 0≤constanteDelta B A H := by dsimp [constanteDelta]; positivity
  refine ⟨N,constanteDelta B A H,hC,?_⟩
  intro n hn D hD hu hgap
  have hsize : L≤(n:ℝ) := hN.trans (by exact_mod_cast hn)
  dsimp only [L] at hsize
  have h1 : 0≤1024*H^2*M := by positivity
  have h2 : 0≤32*B := by positivity
  have h3 : 0≤4*H*(65014*B^2) := by positivity
  have hnR : 0<(n:ℝ) := by linarith
  have hn' : 0<n := by exact_mod_cast hnR
  have hgap' : ‖D-U n‖<1 := hgap.trans_lt (by linarith)
  obtain ⟨p,hp,huniq,_,_,hT,x,y,hx,hy,he⟩ := existe_punto_torre_clase hn' hD hM hγ hu hg hgap
    (show 1024*H^2*M≤n by linarith)
  have hinv := cotas_inversa_hessiano hn' hD hM hγ hu hg hgap
  have hMB : M≤B := by dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_right hH hM0,hM0]
  refine ⟨p,hp,huniq,expansion_delta_con_punto hn' D p hD hgap' hp.1 hp.2.1 x y he
    (det_hessiano_pos_de_brecha _ (show 0<(88/100)*γ by positivity) hT).ne'
    hB hA hH0 (fun i j => (hu i j).trans (div_le_div_of_nonneg_right hMB hnR.le)) ?_ ?_
    hinv.1 hinv.2 (by linarith)⟩
  · intro i j
    apply (abs_add_le _ _).trans
    exact (add_le_add (hx i) (hy j)).trans_eq (by dsimp [B,H]; ring)
  · apply (div_le_iff₀ hnR).mpr
    linarith

/-- Ambas afirmaciones de A.9 con una constante uniforme para el resto y el coeficiente. -/
theorem lema_expansion_delta {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, N≤n → ∀ D : Matrix (Fin n) (Fin n) ℝ,
      D∈doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) → ‖D-U n‖≤1-γ →
      |deltaIncidencia D|≤C ∧ ∃ p, PuntoTorre D p ∧ (∀ q, PuntoTorre D q → q=p) ∧
        |errorTorre D p-calE D-deltaIncidencia D/n|≤C/(n:ℝ)^2 := by
  obtain ⟨N,C,hC,hΔ⟩ := expansion_delta_uniforme hM hγ hg
  let A := 12*M/γ
  let F := cotaPhiTorre M γ+(4*A^3+4*A^2+A)
  refine ⟨max 1 N,max C F,hC.trans (le_max_left ..),?_⟩
  intro n hn D hD hu hgap
  have hh := max_le_iff.mp hn
  obtain ⟨p,hp,huniq,hr⟩ := hΔ n hh.2 D hD hu hgap
  refine ⟨?_,p,hp,huniq,hr.trans (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg _))⟩
  apply le_trans _ (le_max_right C F)
  have he := identidad_torre_incidencia hh.1 D hD (hgap.trans_lt (by linarith))
  have h1 := coeficiente_estatico_acotado hh.1 hD hM hγ hu hg hgap
  have h2 := lema_2_1_coeficiente hh.1 hD hγ hu hgap
  rw [show deltaIncidencia D=phiTorre D-fe D by linarith only [he]]
  exact (abs_sub _ _).trans (add_le_add h2 h1)

/-- Corolario A.14 para un peso que admite el escalado biestocástico D de la clase.
La hipótesis externa es el enunciado estático (L*) [ap_identidad.tex:76–85]. -/
theorem transferencia_torre_de_estatica (hL : HipLestrella) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, N≤n → ∀ D w : Matrix (Fin n) (Fin n) ℝ,
      D∈doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) → ‖D-U n‖≤1-γ →
      ∀ x y : Fin n → ℝ, (∀ i j, D i j=w i j*Real.exp (x i+y j)) →
      ∃ p, PuntoTorre w p ∧ (∀ q, PuntoTorre w q → q=p) ∧
        |errorTorre w p-phiTorre D/n|≤C/(n:ℝ)^2 := by
  obtain ⟨N,C,hC,hΔ⟩ := expansion_delta_uniforme hM hγ hg
  obtain ⟨K,F,hF⟩ := hL M γ hM hγ hg
  refine ⟨max 1 (max N K),C+|F|,add_nonneg hC (abs_nonneg _),?_⟩
  intro n hn D w hD hu hgap x y hxy
  have h1 := max_le_iff.mp hn
  have h2 := max_le_iff.mp h1.2
  obtain ⟨p,hp,_,hδ⟩ := hΔ n h2.1 D hD hu hgap
  have hst := hF n h2.2 D hD hu hgap
  have hwp := punto_torre_de_escalado x y hxy hp
  refine ⟨p,hwp,fun q hq => punto_torre_unico hq hwp,?_⟩
  rw [← invariancia_error_torre D w p x y hD hp hxy,← identidad_torre_incidencia h1.1 D hD
    (hgap.trans_lt (by linarith))]
  rw [add_div,show errorTorre D p-(fe D/n+deltaIncidencia D/n)=
    (errorTorre D p-calE D-deltaIncidencia D/n)+(calE D-fe D/n) by ring]
  apply (abs_add_le _ _).trans
  rw [add_div]
  exact add_le_add hδ (hst.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)))

end Erdos725.Articulo1

