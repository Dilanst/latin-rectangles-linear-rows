import Erdos725Articulo1.Incidencia
import Erdos725Articulo1.CoefClaseGeneral
import Erdos725Articulo1.CoefResidual

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Fórmula de rango uno para la inversa ajustada en el punto biestocástico
[ap_delta.tex:4–8]. -/
theorem formula_inversa_hessiano {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D∈doublyStochastic ℝ (Fin n)) (hgap : ‖D-U n‖<1) :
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
    obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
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
  rw [hessiano_ajustado_eq hD]
  change ((1+B)+P)*(V-(1/2:ℝ) • P)=1
  rw [mul_sub,Matrix.mul_smul,add_mul,hLV,hPV,add_mul,add_mul,one_mul,hBP,hPP,add_zero]
  module

/-- Tamaño por entrada de la corrección a la identidad y norma de filas del inverso
[ap_delta.tex:50–53]. -/
theorem cotas_inversa_hessiano {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D∈doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (hu : ∀ i j, D i j≤M/n) (hg : γ≤1) (hgap : ‖D-U n‖≤1-γ) :
    (∀ i j, |((hessianoAjustado D)⁻¹-1) i j|≤(12*M/γ+1/4)/n) ∧
      ∀ i, ∑ j, |(hessianoAjustado D)⁻¹ i j| ≤3/2+7*Real.sqrt M/γ := by
  have hh : ‖D-U n‖<1 := hgap.trans_lt (by linarith)
  constructor
  · intro i j
    have hk : |CoefResidual.K (D-U n) i j|≤(12*M/γ)/n := by
      rw [← CoefResidual.forma_bloques _ hh]
      exact entrada_nucleo_real hn hD hM hγ hu hg hgap i j
    rw [formula_inversa_hessiano hn hD hh]
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mediaLineas,Matrix.of_apply]
    rw [show (1:Matrix (Fin n ⊕ Fin n) _ ℝ) i j-CoefResidual.K (D-U n) i j-1/2*(1/(2*(n:ℝ)))-
        (1:Matrix (Fin n ⊕ Fin n) _ ℝ) i j =
      -(CoefResidual.K (D-U n) i j+1/2*(1/(2*(n:ℝ)))) by ring,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0≤(1:ℝ)/2*(1/(2*(n:ℝ))))]
    calc
      _ ≤ (12*M/γ)/n+1/2*(1/(2*(n:ℝ))) := add_le_add hk le_rfl
      _ = _ := by ring
  · obtain ⟨T,hT,ht⟩ := inversa_margenes_completos hn hD hM hγ hu hg hgap
    have he : hessianoAjustado D=1+masaBloque D+mediaSignada n := by
      rw [hessiano_ajustado_eq hD,add_assoc,simetrico_mas_media,← add_assoc]
    rw [he,Matrix.inv_eq_right_inv hT]
    exact ht

end Erdos725.Articulo1

