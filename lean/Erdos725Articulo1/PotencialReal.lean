import Erdos725Articulo1.HessianoReal

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

variable {n : ℕ}

private theorem cuad_constante_real {n : ℕ} (hn : 0<n) (u : Fin n → ℝ) (hu : ∑ i, u i=1) :
    (∑ i, u i^2)=(∑ i,(u i-1/(n:ℝ))^2)+1/n := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he (i : Fin n) : (u i-1/(n:ℝ))^2 = u i^2-(2/n)*u i+(1/n)^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hu,mul_one,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]; field_simp; ring

theorem masa_cuadrada_descentrada_real {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (a : Fin n ⊕ Fin n) :
    masaCuadradaLinea D a=diagCentradoTorre D a+1/n := by
  obtain ⟨hr,hc⟩ := hD
  cases a with
  | inl i => simpa [masaCuadradaLinea,diagCentradoTorre,mul_apply,U,sq] using cuad_constante_real hn _ (hr i)
  | inr j => simpa [masaCuadradaLinea,diagCentradoTorre,mul_apply,U,sq] using cuad_constante_real hn _ (hc j)

private theorem ecuacion_zeta_real {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hg : ‖D-U n‖<1) :
    (1+Propagador.simetrico D)*(1-CoefResidual.K (D-U n))=1 := by
  let B := Propagador.simetrico D
  have hnorm : ‖-B‖<1 := by rw [norm_neg]; exact (norma_bloque_simetrico _).trans_lt hg
  have hu : IsUnit (1+B) := by simpa using (show IsUnit (1- -B) from (Units.oneSub (-B) hnorm).isUnit)
  have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hh : B*(1+B)⁻¹=CoefResidual.K (D-U n) := CoefResidual.forma_bloques _ hg
  have ht := hi
  rw [add_mul,one_mul,hh] at ht
  rw [show 1-CoefResidual.K (D-U n)=(1+B)⁻¹ from (eq_sub_of_add_eq ht).symm]
  exact hi

private theorem margenes_gram_real {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i,diagCentradoTorre D (.inl i))=((D-U n)ᵀ*(D-U n)).trace ∧
    (∑ j,diagCentradoTorre D (.inr j))=((D-U n)ᵀ*(D-U n)).trace := by
  constructor
  · simpa [diagCentradoTorre,trace] using (Matrix.trace_mul_comm (D-U n) (D-U n)ᵀ)
  · rfl

private theorem medias_matriz_centrada_real {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) :
    (∀ i, ∑ j, (D-U n) i j=0) ∧ (∀ j, ∑ i, (D-U n) i j=0) := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  obtain ⟨hr,hc⟩ := hD
  constructor <;> intro i <;> simp [U,sum_sub_distrib,hr,hc,hn0]

theorem sumas_zeta_torre_real {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (hg : ‖D-U n‖<1) :
    (∑ i,zetaTorre D (.inl i))=((D-U n)ᵀ*(D-U n)).trace ∧
    (∑ j,zetaTorre D (.inr j))=((D-U n)ᵀ*(D-U n)).trace := by
  have hz : (1+Propagador.simetrico D) *ᵥ zetaTorre D = diagCentradoTorre D := by
    rw [zetaTorre,mulVec_mulVec,ecuacion_zeta_real D hg,one_mulVec]
  rw [add_mulVec,one_mulVec] at hz
  obtain ⟨hr,hc⟩ := medias_matriz_centrada_real hn D hD
  constructor
  · have hh := congrArg (fun y : Fin n ⊕ Fin n → ℝ => ∑ i, y (.inl i)) hz
    simp [mulVec,dotProduct,Propagador.simetrico,Fintype.sum_sum_type,sum_add_distrib] at hh
    rw [sum_comm (f:=fun i j => (D i j-U n i j)*zetaTorre D (.inr j))] at hh
    simp only [Matrix.sub_apply] at hc
    simpa only [← sum_mul,hc,zero_mul,sum_const_zero,add_zero,(margenes_gram_real D).1] using hh
  · have hh := congrArg (fun y : Fin n ⊕ Fin n → ℝ => ∑ j, y (.inr j)) hz
    simp [mulVec,dotProduct,Propagador.simetrico,Fintype.sum_sum_type,sum_add_distrib] at hh
    rw [sum_comm (f:=fun j i => (D i j-U n i j)*zetaTorre D (.inl i))] at hh
    simp only [Matrix.sub_apply] at hr
    simpa only [← sum_mul,hr,zero_mul,sum_const_zero,add_zero,(margenes_gram_real D).2] using hh

theorem potencial_en_bloques_real {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (hg : ‖D-U n‖<1) (a : Fin n ⊕ Fin n) :
    potencialLinealTorre D a= -zetaTorre D a+(((D-U n)ᵀ*(D-U n)).trace-1)/(2*n) := by
  let e : Fin n ⊕ Fin n → ℝ := fun _ => 1/(n:ℝ)
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hq : masaCuadradaLinea D=diagCentradoTorre D+e := funext (masa_cuadrada_descentrada_real hn D hD)
  have hb : Propagador.simetrico D *ᵥ e=0 := by
    obtain ⟨hr',hc'⟩ := hD
    ext i; cases i <;> simp [Propagador.simetrico,mulVec,dotProduct,Fintype.sum_sum_type,e,← sum_mul,U,hr',hc',hn0]
  have hh : (1+Propagador.simetrico D) *ᵥ e=e := by rw [add_mulVec,one_mulVec,hb,add_zero]
  have hi : (1-CoefResidual.K (D-U n))*(1+Propagador.simetrico D)=1 :=
    mul_eq_one_comm.mp (ecuacion_zeta_real D hg)
  have hk : (1-CoefResidual.K (D-U n)) *ᵥ e=e := by
    conv_lhs => rw [← hh,mulVec_mulVec,hi,one_mulVec]
  have hmean : (mediaLineas n *ᵥ masaCuadradaLinea D) a =
      (((D-U n)ᵀ*(D-U n)).trace+1)/(n:ℝ) := by
    simp only [mediaLineas,mulVec,dotProduct,Matrix.of_apply,← mul_sum,hq,Pi.add_apply,sum_add_distrib,
      Fintype.sum_sum_type,(margenes_gram_real D).1,(margenes_gram_real D).2,e,sum_const,card_univ,
      Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [potencialLinealTorre,formula_inversa_hessiano_real hn hD hg,sub_mulVec,Matrix.smul_mulVec,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hmean,hq,mulVec_add,hk]
  change -(zetaTorre D a+1/(n:ℝ)-_) = _
  ring

theorem green_casilla_descentrado_real {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (hg : ‖D-U n‖<1) (i j : Fin n) :
    let b := D-U n
    greenEnCasilla D i j-2 = aditivoTorre (-(CoefResidual.K b).diag) i j-2*(b*CoefResidual.G b) i j-1/n := by
  dsimp only
  rw [greenEnCasilla,formula_inversa_hessiano_real hn hD hg]
  simp [aditivoTorre,CoefResidual.K,mediaLineas,-Matrix.transpose_mul,-Matrix.transpose_sub]
  ring

theorem delta_igual_en_la_clase_real {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (hg : ‖D-U n‖<1) :
    deltaProyeccion D = deltaIncidencia D := by
  simp only [deltaProyeccion,deltaIncidencia,green_casilla_descentrado_real hn D hD hg]
  rw [igualdad_coeficientes_torre D _ _ _ (ecuacion_potencial_lineal_torre_real hn D hD hg)]

end Erdos725.Articulo1
