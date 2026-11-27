import Erdos725Articulo1.FormaDeltaCompleta

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

variable {n : ℕ}

/-- Las dos familias de sumas valen uno, con entradas reales de ambos signos. -/
def MargenesUno (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j,D i j=1) ∧ (∀ j, ∑ i,D i j=1)

private theorem suma_masa_completa_real {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : MargenesUno D) (i : Fin n ⊕ Fin n) : ∑ j, masaBloque D i j=1 := by
  obtain ⟨hr,hc⟩ := hD
  cases i <;> simp [masaBloque,Fintype.sum_sum_type,hr,hc]

theorem hessiano_ajustado_eq_real {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : MargenesUno D) :
    hessianoAjustado D=1+Propagador.simetrico D+mediaLineas n := by
  simp only [hessianoAjustado,suma_masa_completa_real hD,diagonal_one,add_assoc,simetrico_mas_media]

private theorem forma_add_real {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (z : ι → ℝ) :
    formaLineas (A+B) z=formaLineas A z+formaLineas B z := by
  simp [formaLineas,mul_add,add_mul,sum_add_distrib]

private theorem forma_media_real {n : ℕ} (z : Fin n ⊕ Fin n → ℝ) :
    formaLineas (mediaLineas n) z = (∑ i, z i)^2/(2*n) := by
  simp only [formaLineas,mediaLineas,Matrix.of_apply,← mul_sum,← sum_mul]
  ring

theorem brecha_hessiano_ajustado_real {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : MargenesUno D) {γ : ℝ} (hg : ‖D-U n‖ ≤ 1-γ)
    (z : Fin n ⊕ Fin n → ℝ) : γ*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado D) z := by
  let B := Propagador.simetrico D
  have h1 : formaLineas 1 z=∑ i, z i^2 := by simp [formaLineas,one_apply,mul_ite,ite_mul,sq]
  have hb : |formaLineas B z| ≤ (1-γ)*(∑ i, z i^2) := (forma_cuadratica_le_norma B z).trans
    (mul_le_mul_of_nonneg_right ((norma_bloque_simetrico _).trans hg) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hessiano_ajustado_eq_real hD,forma_add_real,forma_add_real,h1,forma_media_real]
  have hnon : 0≤(∑ i, z i)^2/(2*n) := by positivity
  change γ*(∑ i, z i^2) ≤ (∑ i, z i^2)+formaLineas B z+_
  linarith [(abs_le.mp hb).1]

theorem formula_inversa_hessiano_real {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : MargenesUno D) (hgap : ‖D-U n‖<1) :
    (hessianoAjustado D)⁻¹=1-CoefResidual.K (D-U n)-(1/2:ℝ) • mediaLineas n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let B := Propagador.simetrico D
  let V := (1+B)⁻¹
  let P := mediaLineas n
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hnorm : ‖-B‖<1 := by rw [norm_neg]; exact (norma_bloque_simetrico _).trans_lt hgap
  have hu : IsUnit (1+B) := by simpa using (show IsUnit (1- -B) from (Units.oneSub (-B) hnorm).isUnit)
  have hLV : (1+B)*V=1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hker : B*V=1-V := by rw [← hLV,add_mul,one_mul]; abel
  have hK : B*V=CoefResidual.K (D-U n) := CoefResidual.forma_bloques _ hgap
  have hV : 1-CoefResidual.K (D-U n)=V := by rw [← hK,hker]; abel
  have hsum (i : Fin n ⊕ Fin n) : ∑ j, B i j=0 := by
    obtain ⟨hr,hc⟩ := hD
    cases i <;> simp [B,Fintype.sum_sum_type,Propagador.simetrico,U,sum_sub_distrib,hr,hc,hn0]
  have hPB : P*B=0 := by
    ext i j
    have he (t : Fin n ⊕ Fin n) : B t j=B j t := congrArg (fun A : Matrix _ _ ℝ => A j t) (Propagador.simetria D)
    simp only [Matrix.mul_apply,P,mediaLineas,Matrix.of_apply,← mul_sum,he,hsum,mul_zero,Matrix.zero_apply]
  have hBP : B*P=0 := by
    ext i j
    simp only [Matrix.mul_apply,P,mediaLineas,Matrix.of_apply,← sum_mul,hsum,zero_mul,Matrix.zero_apply]
  have hPsum (i : Fin n ⊕ Fin n) : (∑ t, P i t)=1 := by
    simp [P,mediaLineas,Fintype.card_sum]; field_simp; ring
  have hPP : P*P=P := by
    ext i j
    change (∑ t, P i t*(1/(2*(n:ℝ)))) = _
    rw [← sum_mul,hPsum,one_mul]; rfl
  have hPV : P*V=P := calc
    _ = (P*(1+B))*V := by rw [mul_add,mul_one,hPB,add_zero]
    _ = P := by rw [Matrix.mul_assoc,hLV,mul_one]
  rw [hV]
  apply Matrix.inv_eq_right_inv
  rw [hessiano_ajustado_eq_real hD]
  change ((1+B)+P)*(V-(1/2:ℝ) • P)=1
  rw [mul_sub,Matrix.mul_smul,add_mul,hLV,hPV,add_mul,add_mul,one_mul,hBP,hPP,add_zero]
  module

private theorem incidencia_fila_real {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (operadorIncidencia D *ᵥ θ) (.inl i)=∑ j, D i j*aditivoTorre θ i j := by
  simp [operadorIncidencia,Matrix.mulVec,dotProduct,
    Fintype.sum_sum_type,masaBloque,Matrix.diagonal_apply,aditivoTorre,mul_add,Finset.sum_add_distrib,
    sum_mul,ite_mul]

private theorem incidencia_col_real {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n ⊕ Fin n → ℝ) (j : Fin n) :
    (operadorIncidencia D *ᵥ θ) (.inr j)=∑ i, D i j*aditivoTorre θ i j := by
  simp [operadorIncidencia,Matrix.mulVec,dotProduct,
    Fintype.sum_sum_type,masaBloque,Matrix.diagonal_apply,aditivoTorre,mul_add,Finset.sum_add_distrib,
    sum_mul,ite_mul,add_comm]

private theorem gauge_incidencia_real {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    signoLinea ⬝ᵥ (operadorIncidencia D *ᵥ z)=0 := by
  simp only [dotProduct,Fintype.sum_sum_type,signoLinea,Sum.elim_inl,Sum.elim_inr,
    incidencia_fila_real,incidencia_col_real,one_mul,neg_one_mul,sum_neg_distrib]
  rw [sum_comm (f:=fun i j => D i j*aditivoTorre z i j)]
  abel

private theorem gauge_media_real {n : ℕ} (_hn : 0<n) (z : Fin n ⊕ Fin n → ℝ) :
    mediaSignada n *ᵥ z=fun a => signoLinea a*(signoLinea ⬝ᵥ z)/(2*n) := by
  ext a
  simp only [mulVec,dotProduct,mediaSignada,Matrix.of_apply,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem ecuacion_potencial_lineal_torre_real {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (hg : ‖D-U n‖<1) :
    operadorIncidencia D *ᵥ potencialLinealTorre D = -masaCuadradaLinea D := by
  let z := potencialLinealTorre D
  have hdet := det_hessiano_pos_de_brecha D (sub_pos.mpr hg)
    (brecha_hessiano_ajustado_real hD (by linarith : ‖D-U n‖≤1-(1-‖D-U n‖)))
  have hz : hessianoAjustado D *ᵥ z = -masaCuadradaLinea D := by
    dsimp only [z,potencialLinealTorre]
    rw [mulVec_neg,mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet.ne'),one_mulVec]
  change (operadorIncidencia D + mediaSignada n) *ᵥ z = _ at hz
  rw [add_mulVec] at hz
  have hq : signoLinea ⬝ᵥ masaCuadradaLinea D=0 := by
    simp only [dotProduct,Fintype.sum_sum_type,masaCuadradaLinea,signoLinea,Sum.elim_inl,Sum.elim_inr,
      one_mul,neg_one_mul,sum_neg_distrib]
    rw [sum_comm (f:=fun i j => D i j^2)]
    abel
  have h1 := congrArg (fun y => signoLinea ⬝ᵥ y) hz
  change signoLinea ⬝ᵥ (_+_) = signoLinea ⬝ᵥ (-_) at h1
  rw [dotProduct_add,dotProduct_neg,hq,gauge_incidencia_real,zero_add,neg_zero,gauge_media_real hn] at h1
  let t := signoLinea ⬝ᵥ z
  change (∑ i, signoLinea i*(signoLinea i*t/(2*n)))=0 at h1
  have ht : t=0 := by
    simp [signoLinea,Fintype.sum_sum_type] at h1
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp [hn0] at h1
    nlinarith [show (0:ℝ)<n by exact_mod_cast hn]
  have hzero : mediaSignada n *ᵥ z=0 := by rw [gauge_media_real hn]; ext i; simp [show signoLinea ⬝ᵥ z=0 from ht]
  rw [hzero,add_zero] at hz
  exact hz

end Erdos725.Articulo1
