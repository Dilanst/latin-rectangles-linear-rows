import Erdos725Articulo1.CierreTorre
import Erdos725Articulo1.EstabilidadMenor

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Aplicación simultánea de (T) al padre y al menor de codimensión a lo sumo dos.
La primera cota conserva el incremento del coeficiente; la segunda es la que se
usa para las probabilidades de 6.1 [casillas.tex:39–54]. -/
theorem traslado_incremento_menor {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ E B : ℝ, 0≤E ∧ 0≤B ∧ ∀ {k K r : ℕ}, N≤K → K=k+r → r≤2 →
    ∀ (D w : Matrix (Fin K) (Fin K) ℝ) (f g : Fin k ↪ Fin K),
    D∈doublyStochastic ℝ (Fin K) → (∀ i j,D i j≤M/K) → ‖D-U K‖≤1-γ →
    ∀ a b : Fin K→ℝ, (∀ i j,D i j=w i j*Real.exp (a i+b j)) →
    ∃ x y : Fin k→ℝ, let Q := escalarMenor D f g x y
    Q∈doublyStochastic ℝ (Fin k) ∧
    ∀ (p : Matrix (Fin K) (Fin K) ℝ) (q : Matrix (Fin k) (Fin k) ℝ),
    PuntoTorre w p → PuntoTorre (w.submatrix f g) q →
    |(errorTorre (w.submatrix f g) q-errorTorre w p)-(phiTorre Q/k-phiTorre D/K)|≤E/(K:ℝ)^2 ∧
    |errorTorre (w.submatrix f g) q-errorTorre w p|≤B/(K:ℝ) := by
  have hM2 : 1≤2*M := by linarith
  have hγ2 : 0<γ/2 := by positivity
  have hg2 : γ/2≤1 := by linarith
  obtain ⟨n1,R,hR,h1⟩ := transferencia_torre hM hγ hg
  obtain ⟨n2,S,hS,h2⟩ := transferencia_torre hM2 hγ2 hg2
  obtain ⟨n3,_,_,h3⟩ := estabilidad_uniforme_menor hM hγ hg
  let B := 2*|cotaPhiTorre (2*M) (γ/2)+S|+|cotaPhiTorre M γ+R|
  have hB : 0≤B := by dsimp only [B]; positivity
  refine ⟨4+n1+n2+n3,4*S+R,B,by positivity,hB,?_⟩
  intro k K r hN hK hr D w f g hD hu hgap a b hab
  have hkpos : 0<k := by omega
  have hKR : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hkpos
  have htwo : (K:ℝ)≤2*k := by exact_mod_cast (show K≤2*k by omega)
  obtain ⟨x,y,hQ,hqsize,hqgap,_,_,_⟩ := h3 (by omega) hK hr f g hD hu hgap
  let Q := escalarMenor D f g x y
  let v := w.submatrix f g
  have hxy (i j) : Q i j=v i j*Real.exp ((a (f i)+x i)+(b (g j)+y j)) := by
    dsimp [Q,v,escalarMenor]
    rw [hab]
    simp only [Real.exp_add]
    ring
  obtain ⟨p',_,hup,hpe⟩ := h1 K (by omega) D w hD hu hgap a b hab
  obtain ⟨q',_,huq,hqe⟩ := h2 k (by omega) Q v hQ hqsize hqgap _ _ hxy
  refine ⟨x,y,hQ,?_⟩
  intro p q hp hq
  obtain rfl := hup p hp
  obtain rfl := huq q hq
  have hpar := errorTorre_acotado_de_T (show 0<K by omega) hD hM hγ hu hgap hpe
  have hmin := errorTorre_acotado_de_T hkpos hQ hM2 hγ2 hqsize hqgap hqe
  have hscale {c : ℝ} (cc : 0≤c) : c/k≤2*c/K :=
    (div_le_div_iff₀ hkR hKR).mpr (by nlinarith only [mul_le_mul_of_nonneg_left htwo cc])
  have hscale2 : S/(k:ℝ)^2≤4*S/(K:ℝ)^2 :=
    (div_le_div_iff₀ (sq_pos_of_pos hkR) (sq_pos_of_pos hKR)).mpr (by
      have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKR.le htwo 2) hS
      linarith only [H])
  constructor
  · change |(errorTorre v q-errorTorre w p)-(phiTorre Q/k-phiTorre D/K)|≤_
    rw [show (errorTorre v q-errorTorre w p)-(phiTorre Q/k-phiTorre D/K)=
      (errorTorre v q-phiTorre Q/k)-(errorTorre w p-phiTorre D/K) by ring]
    exact (abs_sub ..).trans ((add_le_add (hqe.trans hscale2) hpe).trans_eq (add_div ..).symm)
  · apply (abs_sub ..).trans
    apply (add_le_add hmin hpar).trans
    have hm := (div_le_div_of_nonneg_right (le_abs_self (cotaPhiTorre (2*M) (γ/2)+S)) hkR.le).trans
      (hscale (abs_nonneg _))
    exact (add_le_add hm (div_le_div_of_nonneg_right (le_abs_self _) hKR.le)).trans_eq (add_div ..).symm

end Erdos725.Articulo1
