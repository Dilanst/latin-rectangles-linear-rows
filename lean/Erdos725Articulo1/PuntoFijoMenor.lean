import Erdos725Articulo1.Enunciados
import Mathlib.Topology.MetricSpace.Contracting

open Finset Matrix
open scoped NNReal

namespace Erdos725.Articulo1

/-- Resto de la aproximación lineal de la exponencial en el origen. -/
noncomputable def restoEscala (t : ℝ) := Real.exp t-1-t

theorem resto_escala_lipschitz {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (hR : R≤1) :
    |restoEscala a-restoEscala b| ≤ 2*R*|a-b| := by
  have hder (t : ℝ) : HasDerivAt restoEscala (Real.exp t-1) t := by
    simpa [restoEscala] using ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
  have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hder t).hasDerivWithinAt)
    (fun t ht => by
      have ht' : |t|≤R := abs_le.mpr ht
      simpa only [Real.norm_eq_abs] using (Real.abs_exp_sub_one_le (ht'.trans hR)).trans
        (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ)≤2)))
    (abs_le.mp hb) (abs_le.mp ha)
  simpa only [Real.norm_eq_abs] using h

/-- Acción de una matriz en la norma supremo mediante la suma absoluta de cada fila. -/
theorem norma_accion_por_filas {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) {H : ℝ} (hH : 0≤H) (hT : ∀ i, ∑ j, |T i j| ≤ H)
    (u : ι → ℝ) : ‖T *ᵥ u‖ ≤ H*‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hH (norm_nonneg _))).mpr
  intro i
  change |∑ j, T i j*u j| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, |T i j| * ‖u‖ := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _)

/-- Suma de los restos exponenciales en las ecuaciones de los márgenes. -/
noncomputable def restoMargenes {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (z : ι → ℝ) (i : ι) := ∑ j, P i j * restoEscala (z i+z j)

theorem resto_margenes_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hp : ∀ i j, 0≤P i j) (hs : ∀ i, ∑ j, P i j ≤ 1)
    {z w : ι → ℝ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (hR : 2*R≤1) :
    ‖restoMargenes P z-restoMargenes P w‖ ≤ 8*R*‖z-w‖ := by
  have h0 := (norm_nonneg z).trans hz
  have hab (v : ι → ℝ) (hv : ‖v‖≤R) (i j : ι) : |v i+v j| ≤ 2*R := by
    apply (abs_add_le _ _).trans
    linarith [show |v i|≤R from (norm_le_pi_norm v i).trans hv,
      show |v j|≤R from (norm_le_pi_norm v j).trans hv]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |(∑ j, P i j*restoEscala (z i+z j)) - ∑ j, P i j*restoEscala (w i+w j)| ≤ _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, P i j*(8*R*‖z-w‖) := by
      apply sum_le_sum
      intro j _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hp i j)]
      apply mul_le_mul_of_nonneg_left _ (hp i j)
      apply (resto_escala_lipschitz (hab z hz i j) (hab w hw i j) hR).trans
      have hd : |(z i+z j)-(w i+w j)| ≤ 2*‖z-w‖ := by
        rw [show (z i+z j)-(w i+w j)=(z-w) i+(z-w) j by simp; ring]
        apply (abs_add_le _ _).trans
        linarith [show |(z-w) i| ≤ ‖z-w‖ from norm_le_pi_norm (z-w) i,
          show |(z-w) j| ≤ ‖z-w‖ from norm_le_pi_norm (z-w) j]
      nlinarith [mul_le_mul_of_nonneg_left hd h0]
    _ ≤ _ := by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right (hs i) (by positivity : 0≤8*R*‖z-w‖)

/-- Solución cuantitativa de las ecuaciones de margen con un inverso aproximado.
La contracción actúa en el espacio de las funciones con la norma supremo [ap_menores.tex:46–52]. -/
theorem existe_cero_margenes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P J T : Matrix ι ι ℝ) (v : ι → ℝ) {d H : ℝ} (hd : 0≤d) (hH : 0≤H)
    (hv : ‖v‖≤d) (hp : ∀ i j, 0≤P i j) (hs : ∀ i, ∑ j, P i j ≤ 1)
    (ht : ∀ i, ∑ j, |T i j| ≤ H) (he : ∀ i, ∑ j, |(1-J*T) i j| ≤ 1/4)
    (hball : 4*H*d≤1) (hsize : 16*H^2*d≤1/4) :
    ∃ z : ι → ℝ, ‖z‖ ≤ 2*H*d ∧ v+J *ᵥ z+restoMargenes P z=0 := by
  let F (u : ι → ℝ) := (1-J*T) *ᵥ u-v-restoMargenes P (T *ᵥ u)
  let s := Metric.closedBall (0 : ι → ℝ) (2*d)
  have hmem (u : ι → ℝ) : u∈s ↔ ‖u‖≤2*d := by simp [s,Metric.mem_closedBall]
  have hzero : (0 : ι → ℝ) ∈ s := (hmem _).mpr (by simp; linarith)
  have hF0 : F 0 = -v := by ext i; simp [F,restoMargenes,restoEscala]
  have hL {u w : ι → ℝ} (hu : u∈s) (hw : w∈s) : ‖F u-F w‖ ≤ (1/2:ℝ)*‖u-w‖ := by
    have hTu (x : ι → ℝ) (hx : x∈s) : ‖T *ᵥ x‖ ≤ 2*H*d :=
      (norma_accion_por_filas T hH ht x).trans (by nlinarith [mul_le_mul_of_nonneg_left ((hmem x).mp hx) hH])
    have hnon := resto_margenes_lipschitz P hp hs (hTu u hu) (hTu w hw) (by linarith)
    have hlin := norma_accion_por_filas (1-J*T) (by norm_num : (0:ℝ)≤1/4) he (u-w)
    have hdiff : F u-F w = (1-J*T) *ᵥ (u-w) - (restoMargenes P (T *ᵥ u)-restoMargenes P (T *ᵥ w)) := by
      rw [mulVec_sub]; dsimp [F]; abel
    rw [hdiff]
    apply (norm_sub_le _ _).trans
    rw [← mulVec_sub] at hnon
    have hmul := mul_le_mul_of_nonneg_left (norma_accion_por_filas T hH ht (u-w))
      (show 0≤8*(2*H*d) by positivity)
    linarith [hnon.trans hmul, mul_le_mul_of_nonneg_right hsize (norm_nonneg (u-w))]
  have hmaps : Set.MapsTo F s s := by
    intro u hu
    apply (hmem _).mpr
    have hstep := hL hu hzero
    simp only [sub_zero,hF0] at hstep
    have hv0 : ‖-v‖≤d := by rwa [norm_neg]
    have htri := norm_sub_le (F u- -v) (v)
    have hid : F u- -v-v = F u := by abel
    rw [hid] at htri
    linarith [(hmem _).mp hu]
  have hc : ContractingWith (1/2 : ℝ≥0) (hmaps.restrict F s s) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    change dist (F u) (F w) ≤ ((1/2:ℝ≥0):ℝ) * dist (u:ι → ℝ) w
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hL u.2 w.2
  obtain ⟨u,hu,hfix,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hc hzero (edist_ne_top _ _)
  refine ⟨T *ᵥ u,(norma_accion_por_filas T hH ht u).trans (by nlinarith [mul_le_mul_of_nonneg_left ((hmem _).mp hu) hH]),?_⟩
  have hfix' : (1-J*T) *ᵥ u-v-restoMargenes P (T *ᵥ u)=u := hfix
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at hfix'
  calc
    _ = u-(u-J *ᵥ (T *ᵥ u)-v-restoMargenes P (T *ᵥ u)) := by abel
    _ = 0 := by rw [hfix',sub_self]

end Erdos725.Articulo1

