import Erdos725Articulo1.MasasDelta

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

theorem masa_linea_resta {n : ℕ} (u w : Fin n → Fin n → ℝ) (a : Fin n ⊕ Fin n) :
    masaPorLinea (fun i j => u i j-w i j) a=masaPorLinea u a-masaPorLinea w a := by
  cases a <;> simp [masaPorLinea,sum_sub_distrib]

theorem masa_linea_suma {n : ℕ} (u w : Fin n → Fin n → ℝ) (a : Fin n ⊕ Fin n) :
    masaPorLinea (fun i j => u i j+w i j) a=masaPorLinea u a+masaPorLinea w a := by
  cases a <;> simp [masaPorLinea,sum_add_distrib]

theorem masa_linea_margen {n : ℕ} {D p : Matrix (Fin n) (Fin n) ℝ}
    (hD : D∈doublyStochastic ℝ (Fin n)) (hp : p∈doublyStochastic ℝ (Fin n))
    (s : Fin n → Fin n → ℝ) (a : Fin n ⊕ Fin n) :
    masaPorLinea (fun i j => p i j-D i j-D i j*s i j) a+
      masaPorLinea (fun i j => D i j*s i j) a=0 := by
  rw [masa_linea_resta,masa_linea_resta]
  obtain ⟨_,hDr,hDc⟩ := mem_doublyStochastic_iff_sum.mp hD
  obtain ⟨_,hpr,hpc⟩ := mem_doublyStochastic_iff_sum.mp hp
  cases a <;> simp [masaPorLinea,hDr,hDc,hpr,hpc]

private theorem potencial_equilibrado {n : ℕ} (hn : 0<n) (x y : Fin n → ℝ) :
    ∃ z : Fin n ⊕ Fin n → ℝ, (∀ i j, aditivoTorre z i j=x i+y j) ∧ mediaSignada n *ᵥ z=0 := by
  let g := ((∑ i, x i)-∑ j, y j)/(2*(n:ℝ))
  let z : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => x i-g) (fun j => y j+g)
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hsum : ∑ i, signoLinea i*z i=0 := by
    simp only [Fintype.sum_sum_type,signoLinea,z,Sum.elim_inl,Sum.elim_inr,one_mul,neg_one_mul,
      sum_neg_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [g]; field_simp; ring
  refine ⟨z,fun i j => by simp [aditivoTorre,z],?_⟩
  ext a
  change (∑ i, signoLinea a*signoLinea i/(2*(n:ℝ))*z i)=0
  have he (i : Fin n ⊕ Fin n) : signoLinea a*signoLinea i/(2*(n:ℝ))*z i=
      (signoLinea a/(2*(n:ℝ)))*(signoLinea i*z i) := by ring
  simp only [he,← mul_sum,hsum,mul_zero]

theorem aproximacion_potencial_lineal {n : ℕ} (hn : 0<n) {D p : Matrix (Fin n) (Fin n) ℝ}
    (hD : D∈doublyStochastic ℝ (Fin n)) (hp : p∈doublyStochastic ℝ (Fin n))
    (hr : ‖D-U n‖<1) (x y : Fin n → ℝ) {u H : ℝ} (hu : 0≤u) (hH : 0≤H)
    (hG : ∀ i, ∑ j, |(hessianoAjustado D)⁻¹ i j|≤H)
    (hv : ∀ i j, |(p i j-D i j-D i j*(x i+y j))-D i j^2|≤u) (i j : Fin n) :
    |(x i+y j)-aditivoTorre (potencialLinealTorre D) i j|≤2*H*n*u := by
  obtain ⟨z,hz,hg⟩ := potencial_equilibrado hn x y
  let s := fun i j => x i+y j
  let v := fun i j => p i j-D i j-D i j*s i j
  let q := masaCuadradaLinea D
  let S := hessianoAjustado D
  let G := S⁻¹
  have he : S *ᵥ z= -masaPorLinea v := by
    change (operadorIncidencia D+mediaSignada n) *ᵥ z=_
    rw [add_mulVec,hg,add_zero]
    have hi : operadorIncidencia D *ᵥ z=masaPorLinea (fun i j => D i j*s i j) := by
      ext a; cases a <;> simp [operadorIncidencia,mulVec,dotProduct,Fintype.sum_sum_type,
        masaBloque,diagonal_apply,masaPorLinea,s,← hz,aditivoTorre,mul_add,sum_add_distrib,sum_mul,ite_mul,add_comm]
    rw [hi]
    ext a
    have h := masa_linea_margen hD hp s a
    change _ = -masaPorLinea v a
    linarith only [h]
  have hdet := det_hessiano_pos_de_brecha D (sub_pos.mpr hr)
    (brecha_hessiano_ajustado hD (by linarith : ‖D-U n‖≤1-(1-‖D-U n‖)))
  have hGS : G*S=1 := nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet.ne')
  have heq : z-potencialLinealTorre D=G *ᵥ (q-masaPorLinea v) := by
    have hz' := congrArg (fun w => G *ᵥ w) he
    change G *ᵥ (S *ᵥ z)=G *ᵥ (-masaPorLinea v) at hz'
    rw [mulVec_mulVec,hGS,one_mulVec,mulVec_neg] at hz'
    rw [hz',mulVec_sub]
    dsimp only [potencialLinealTorre,q,G,S]
    abel
  have hnorm : ‖q-masaPorLinea v‖≤n*u := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    change |q a-masaPorLinea v a|≤_
    rw [abs_sub_comm]
    have h := masa_por_linea_cota (fun i j => v i j-D i j^2) hv a
    rw [masa_linea_resta] at h
    exact h
  have hzL : ‖z-potencialLinealTorre D‖≤H*(n*u) := by
    rw [heq]
    exact (norma_accion_por_filas G hH hG _).trans (mul_le_mul_of_nonneg_left hnorm hH)
  have ha (a : Fin n ⊕ Fin n) : |z a-potencialLinealTorre D a|≤H*(n*u) :=
    (norm_le_pi_norm (z-potencialLinealTorre D) a).trans hzL
  rw [← hz]
  dsimp only [aditivoTorre]
  rw [show z (.inl i)+z (.inr j)-(potencialLinealTorre D (.inl i)+potencialLinealTorre D (.inr j))=
    (z (.inl i)-potencialLinealTorre D (.inl i))+(z (.inr j)-potencialLinealTorre D (.inr j)) by ring]
  exact (abs_add_le _ _).trans (by linarith only [ha (.inl i),ha (.inr j)])

end Erdos725.Articulo1

