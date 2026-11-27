import Erdos725Articulo1.TransferenciaTorre
import Erdos725Articulo1.Lestrella

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Corolario A.14, expansión del error de torres para toda máscara que admite
un escalado biestocástico de la clase [ap_identidad.tex:76–85]. -/
theorem transferencia_torre {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, N≤n → ∀ D w : Matrix (Fin n) (Fin n) ℝ,
      D∈doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) → ‖D-U n‖≤1-γ →
      ∀ x y : Fin n → ℝ, (∀ i j, D i j=w i j*Real.exp (x i+y j)) →
      ∃ p, PuntoTorre w p ∧ (∀ q, PuntoTorre w q → q=p) ∧
        |errorTorre w p-phiTorre D/n|≤C/(n:ℝ)^2 :=
  transferencia_torre_de_estatica lestrella hM hγ hg

/-- Lema 2.1, con la cota del coeficiente para todo orden positivo y el error
del predictor en la máscara original, con constante Cφ+CR [base_b.tex:4–10]. -/
theorem lema_2_1 {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    (∀ n : ℕ, 0<n → ∀ D : Matrix (Fin n) (Fin n) ℝ, D∈doublyStochastic ℝ (Fin n) →
      (∀ i j, D i j≤M/n) → ‖D-U n‖≤1-γ → |phiTorre D|≤cotaPhiTorre M γ) ∧
    ∃ N : ℕ, ∃ CR : ℝ, 0≤CR ∧ ∀ n : ℕ, N≤n → ∀ D w : Matrix (Fin n) (Fin n) ℝ,
      D∈doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) → ‖D-U n‖≤1-γ →
      ∀ x y : Fin n → ℝ, (∀ i j, D i j=w i j*Real.exp (x i+y j)) →
      ∃ p, PuntoTorre w p ∧ (∀ q, PuntoTorre w q → q=p) ∧
        |errorTorre w p-phiTorre D/n|≤CR/(n:ℝ)^2 ∧ |errorTorre w p|≤(cotaPhiTorre M γ+CR)/n := by
  refine ⟨fun _ hn _ hD hu hgap => lema_2_1_coeficiente hn hD hγ hu hgap,?_⟩
  obtain ⟨N,CR,hCR,h⟩ := transferencia_torre hM hγ hg
  refine ⟨max 1 N,CR,hCR,?_⟩
  intro n hn D w hD hu hgap x y hxy
  obtain ⟨hpos,hN⟩ := max_le_iff.mp hn
  obtain ⟨p,hp,huniq,herr⟩ := h n hN D w hD hu hgap x y hxy
  exact ⟨p,hp,huniq,herr,errorTorre_acotado_de_T hpos hD hM hγ hu hgap herr⟩

end Erdos725.Articulo1

