import Erdos725Articulo1.RaizMenorGreen

open Finset Matrix
namespace Erdos725.Articulo1

private noncomputable def restoRaices {ι : Type*} [Fintype ι] (P X : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) :=
  ∑ j, (raizTorre (X i j*Real.exp (z i+z j))-raizTorre (X i j)-P i j*(z i+z j))

private theorem resto_raices_lip {ι : Type*} [Fintype ι] (P X : Matrix ι ι ℝ)
    {ε R b : ℝ} (hx : ∀ i j, 0≤X i j) (hε : ∀ i j, X i j≤ε) (he : ε≤1/32)
    (hs : ∀ i, ∑ j, X i j≤2) (hb : ∀ i, ∑ j, |X i j-P i j|≤b) (hr : R≤1/2)
    (z w : ι→ℝ) (hz : 2*‖z‖≤R) (hw : 2*‖w‖≤R) :
    ‖restoRaices P X z-restoRaices P X w‖ ≤ (4*(2*R+32*ε)+2*b)*‖z-w‖ := by
  classical
  have hr0 : 0≤R := le_trans (by positivity) hz
  by_cases hι : Nonempty ι
  · obtain ⟨a⟩ := hι
    have he0 := (hx a a).trans (hε a a)
    have hb0 : 0≤b := (sum_nonneg (fun _ _ => abs_nonneg _)).trans (hb a)
    have hp (v : ι→ℝ) (i j : ι) : |v i+v j|≤2*‖v‖ := by
      apply (abs_add_le _ _).trans
      linarith [show |v i|≤‖v‖ from norm_le_pi_norm v i,show |v j|≤‖v‖ from norm_le_pi_norm v j]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simp only [Real.norm_eq_abs,Pi.sub_apply,restoRaices,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    let L := 2*R+32*ε
    have hL : 0≤L := by dsimp [L]; positivity
    calc
      _ ≤ ∑ j, (X i j*L+|X i j-P i j|)*(2*‖z-w‖) := by
        apply sum_le_sum
        intro j _
        let s := z i+z j
        let t := w i+w j
        have hdiff : |s-t|≤2*‖z-w‖ := by simpa [s,t,Pi.sub_apply,sub_add_sub_comm] using hp (z-w) i j
        have h1 := resto_torre_lipschitz (hx i j) (hε i j) he ((hp z i j).trans hz) ((hp w i j).trans hw) hr
        have h2 : (raizTorre (X i j*Real.exp s)-raizTorre (X i j)-P i j*s)-
            (raizTorre (X i j*Real.exp t)-raizTorre (X i j)-P i j*t) =
            ((raizTorre (X i j*Real.exp s)-X i j*s)-(raizTorre (X i j*Real.exp t)-X i j*t))+
              (X i j-P i j)*(s-t) := by ring
        rw [show (raizTorre (X i j*Real.exp (z i+z j))-raizTorre (X i j)-P i j*(z i+z j))-
            (raizTorre (X i j*Real.exp (w i+w j))-raizTorre (X i j)-P i j*(w i+w j)) = _ from h2]
        apply (abs_add_le _ _).trans
        rw [abs_mul]
        apply (add_le_add h1 le_rfl).trans
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_left hdiff (add_nonneg (mul_nonneg (hx i j) hL) (abs_nonneg _))
      _ ≤ _ := by
        rw [← sum_mul,sum_add_distrib,← sum_mul]
        calc
          _ ≤ (2*L+b)*(2*‖z-w‖) := by gcongr; exacts [hs i,hb i]
          _ = _ := by dsimp [L]; ring
  · haveI : IsEmpty ι := not_nonempty_iff.mp hι
    have hz0 : z=w := funext (fun i => isEmptyElim i)
    simp [hz0]

/-- Corrección exacta de un residuo de masas por contracción para la raíz estacionaria.
La matriz de referencia y el argumento de la raíz pueden ser diferentes. -/
theorem resuelve_residuo_raices {ι : Type*} [Fintype ι] [DecidableEq ι] (P X J T : Matrix ι ι ℝ)
    (v : ι→ℝ) {ε d b H : ℝ} (hd : 0≤d) (hH : 0≤H) (hb : 0≤b) (he0 : 0≤ε) (he : ε≤1/32)
    (hx : ∀ i j, 0≤X i j) (hε : ∀ i j, X i j≤ε) (hs : ∀ i, ∑ j, X i j≤2)
    (hxp : ∀ i, ∑ j, |X i j-P i j|≤b) (hv : ‖v‖≤d)
    (hT : ∀ i, ∑ j, |T i j|≤H) (hJ : ∀ i, ∑ j, |(1-J*T) i j|≤1/4)
    (hR : 4*H*d≤1/2) (hsize : (4*(8*H*d+32*ε)+2*b)*H≤1/4) :
    ∃ z : ι→ℝ, ‖z‖≤2*H*d ∧
      ∀ i, v i+(J *ᵥ z) i+(∑ j, (raizTorre (X i j*Real.exp (z i+z j))-raizTorre (X i j)-P i j*(z i+z j)))=0 := by
  let F (u : ι→ℝ) := (1-J*T) *ᵥ u-v-restoRaices P X (T *ᵥ u)
  have h0 : F 0 = -v := by ext i; simp [F,restoRaices]
  have hTz (u : ι→ℝ) : ‖T *ᵥ u‖≤H*‖u‖ := norma_accion_por_filas T hH hT u
  have hL (u w : ι→ℝ) (hu : ‖u‖≤2*d) (hw : ‖w‖≤2*d) : ‖F u-F w‖≤(1/2:ℝ)*‖u-w‖ := by
    have hTu (a : ι→ℝ) (ha : ‖a‖≤2*d) : 2*‖T *ᵥ a‖≤4*H*d := by
      nlinarith only [hTz a,mul_le_mul_of_nonneg_left ha hH]
    have hnon := resto_raices_lip P X hx hε he hs hxp hR (T *ᵥ u) (T *ᵥ w) (hTu u hu) (hTu w hw)
    have hlin := norma_accion_por_filas (1-J*T) (by norm_num : (0:ℝ)≤1/4) hJ (u-w)
    have heq : F u-F w=(1-J*T) *ᵥ (u-w)-(restoRaices P X (T *ᵥ u)-restoRaices P X (T *ᵥ w)) := by
      rw [mulVec_sub]; dsimp only [F]; abel
    rw [heq,← mulVec_sub] at *
    apply (norm_sub_le _ _).trans
    have hscale := mul_le_mul_of_nonneg_left (hTz (u-w)) (show 0≤4*(2*(4*H*d)+32*ε)+2*b by positivity)
    nlinarith only [hlin,hnon.trans hscale,mul_le_mul_of_nonneg_right hsize (norm_nonneg (u-w))]
  obtain ⟨u,hu,hfix⟩ := cero_por_contraccion F hd (by rwa [h0,norm_neg]) hL
  refine ⟨T *ᵥ u,(hTz u).trans (by nlinarith only [mul_le_mul_of_nonneg_left hu hH]),?_⟩
  have hf : (1-J*T) *ᵥ u-v-restoRaices P X (T *ᵥ u)=u := hfix
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at hf
  intro i
  have hh := congrFun hf i
  simp only [Pi.sub_apply] at hh
  change v i+(J *ᵥ (T *ᵥ u)) i+restoRaices P X (T *ᵥ u) i=0
  linarith only [hh]

end Erdos725.Articulo1
