import Erdos725Articulo1.LogdetMenor
import Erdos725Articulo1.NormalizacionMenor

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Consecuencia de (L*): el logaritmo del permanente de cualquier menor de codimensión
a lo sumo dos, formado directamente en una matriz biestocástica de la clase, cambia en O(1/K).
La constante es uniforme en la elección de sus filas y columnas. -/
theorem log_permanente_menor_clase (hL : HipLestrella) {M γ : ℝ}
    (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ E : ℝ, 0≤E ∧ ∀ {k K r : ℕ}, N≤K → K=k+r → r≤2 →
      ∀ {D : Matrix (Fin K) (Fin K) ℝ} (f g : Fin k ↪ Fin K),
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      0<(D.submatrix f g).permanent ∧ |Real.log (D.submatrix f g).permanent-Real.log D.permanent|≤E/K := by
  obtain ⟨N₂,A,hA,hcl⟩ := estabilidad_uniforme_menor hM hγ hg
  obtain ⟨ND,ED,hED,hDerr⟩ := error_estatico_clase hL hM hγ hg
  obtain ⟨NQ,EQ,hEQ,hQerr⟩ := error_estatico_clase hL (by linarith : 1≤2*M) (by linarith : 0<γ/2) (by linarith)
  let H := 8*M*constanteEscala M γ
  let N₀ := max (176*M*(constanteEscala M γ)^2) (2*H)
  let Cdet := (2*A+64*M)*(1+16*M/γ)
  let Cpot := 8*H^2+4*M*H+4*M
  let E := 4+Cpot+Cdet/2+2*EQ+ED
  have hM0 := zero_le_one.trans hM
  have hCA : 0≤constanteEscala M γ := by unfold constanteEscala; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hCd : 0≤Cdet := by dsimp [Cdet]; positivity
  have hCp : 0≤Cpot := by dsimp [Cpot]; positivity
  refine ⟨max (max N₂ ND) (max (NQ+4) ⌈N₀⌉₊),E,by dsimp [E]; positivity,?_⟩
  intro k K r hN hK hr D f g hD hu hgap
  have hn2 : N₂≤K := by omega
  have hnD : ND≤K := by omega
  have hnQ : NQ≤k := by omega
  have hn0 : N₀≤(K:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈N₀⌉₊≤K by omega))
  have hk : 0<k := by omega
  have hrk : r≤k := by omega
  have hKpos : 0<K := by omega
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hKR : 0<(K:ℝ) := by exact_mod_cast hKpos
  have hr2 : (r:ℝ)≤2 := by exact_mod_cast hr
  have hsize : 88*r*M*(constanteEscala M γ)^2 ≤ K := by
    apply le_trans _ ((le_max_left _ _).trans hn0)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hM0) (sq_nonneg (constanteEscala M γ))]
  obtain ⟨z,y,hz,hy,hq1,_⟩ := existe_escala_menor hk hK f g hD hM hγ hu hg hgap hsize
  obtain ⟨u,v,hq2,hupper,hgap',hdiff,_,_⟩ := hcl hn2 hK hr f g hD hu hgap
  have hsame := escala_menor_unica f g u v z y hq2 hq1
  rw [hsame] at hupper hgap' hdiff
  let Q := escalarMenor D f g z y
  let L := (∑ i, z i)+(∑ j, y j)
  let P := D.submatrix f g
  have hHc : 4*r*M*constanteEscala M γ ≤ H := by
    dsimp [H]; nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hM0) hCA]
  have hpot := suma_potenciales_menor hk hK f g z y hD hM0 hH ((le_max_right _ _).trans hn0) hu
    (fun i => (hz i).trans (div_le_div_of_nonneg_right hHc hKR.le))
    (fun j => (hy j).trans (div_le_div_of_nonneg_right hHc hKR.le)) hq1
  have hpot' : |L-r|≤Cpot/K := hpot.trans (div_le_div_of_nonneg_right (by
    dsimp [Cpot]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hM0) hH,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg r) hr2 2) hM0]) hKR.le)
  have hdet := logdet_menor hk hK hrk f g hM hγ hA hD hq1 hu hupper hgap hgap' hdiff
  let dD := Real.log (1-(D-U K)ᵀ*(D-U K)).det
  let dQ := Real.log (1-(Q-U k)ᵀ*(Q-U k)).det
  have hdet' : |dQ-dD| ≤ Cdet/K := hdet.trans (div_le_div_of_nonneg_right (by
    dsimp [Cdet]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hr2 hM0]) hKR.le)
  have heD := hDerr K hnD D hD hu hgap
  have heQ0 := hQerr k hnQ Q hq1 hupper hgap'
  have heQ : |calE Q|≤2*EQ/K := heQ0.trans ((div_le_div_iff₀ hkR hKR).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left (show (K:ℝ)≤2*k by exact_mod_cast (show K≤2*k by omega)) hEQ]))
  have hfac : |Real.log (normalizadorOrden k)-Real.log (normalizadorOrden K)-r| ≤ 4/(K:ℝ) :=
    (cambio_normalizador hk hK hrk).trans (div_le_div_of_nonneg_right (by linarith) hKR.le)
  have hsc : Q.permanent=Real.exp L*P.permanent := permanente_escala_menor D f g z y
  have hp : 0<P.permanent := pos_of_mul_pos_right (by rw [← hsc]; exact permanente_biestocastico_pos hq1) (Real.exp_pos L).le
  have hlog : Real.log P.permanent=Real.log Q.permanent-L := by
    rw [hsc,Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]; ring
  refine ⟨hp,?_⟩
  have hlogD : Real.log D.permanent=Real.log (normalizadorOrden K)-dD/2+calE D := log_permanente_estatico hKpos hD
  have hlogQ : Real.log Q.permanent=Real.log (normalizadorOrden k)-dQ/2+calE Q := log_permanente_estatico hk hq1
  change |Real.log P.permanent-Real.log D.permanent|≤_
  rw [hlog,hlogD,hlogQ]
  change _≤(4+Cpot+Cdet/2+2*EQ+ED)/K
  rw [add_div,add_div,add_div,add_div]
  rw [show Cdet/2/(K:ℝ)=(Cdet/K)/2 by ring]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hfac).1,(abs_le.mp hfac).2,(abs_le.mp hpot').1,(abs_le.mp hpot').2,
    (abs_le.mp hdet').1,(abs_le.mp hdet').2,(abs_le.mp heQ).1,(abs_le.mp heQ).2,(abs_le.mp heD).1,(abs_le.mp heD).2]

end Erdos725.Articulo1

