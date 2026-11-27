import Erdos725Articulo1.IdentidadTorre
import Erdos725Articulo1.DeltaExacta

open Matrix Finset
namespace Erdos725.Articulo1

noncomputable def masaCuadradaLinea {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => ∑ j, D i j^2) (fun j => ∑ i, D i j^2)

noncomputable def aditivoTorre {n : ℕ} (a : Fin n ⊕ Fin n → ℝ) (i j : Fin n) : ℝ := a (.inl i)+a (.inr j)

noncomputable def operadorIncidencia {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.diagonal (fun i => ∑ j, masaBloque D i j)+masaBloque D

private theorem incidencia_fila {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (operadorIncidencia D *ᵥ θ) (.inl i)=∑ j, D i j*aditivoTorre θ i j := by
  simp [operadorIncidencia,Matrix.mulVec,dotProduct,
    Fintype.sum_sum_type,masaBloque,Matrix.diagonal_apply,aditivoTorre,mul_add,Finset.sum_add_distrib,
    sum_mul,ite_mul]

private theorem incidencia_col {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n ⊕ Fin n → ℝ) (j : Fin n) :
    (operadorIncidencia D *ᵥ θ) (.inr j)=∑ i, D i j*aditivoTorre θ i j := by
  simp [operadorIncidencia,Matrix.mulVec,dotProduct,
    Fintype.sum_sum_type,masaBloque,Matrix.diagonal_apply,aditivoTorre,mul_add,Finset.sum_add_distrib,
    sum_mul,ite_mul,add_comm]

theorem margenes_residuo_torre {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n ⊕ Fin n → ℝ)
    (h : operadorIncidencia D *ᵥ θ = -masaCuadradaLinea D) :
    (∀ i, ∑ j, D i j*(D i j+aditivoTorre θ i j)=0) ∧
    (∀ j, ∑ i, D i j*(D i j+aditivoTorre θ i j)=0) := by
  constructor
  · intro i
    have hi := congrFun h (.inl i)
    rw [incidencia_fila] at hi
    simp only [Pi.neg_apply,masaCuadradaLinea,Sum.elim_inl] at hi
    simp only [mul_add,← sq,sum_add_distrib,hi,add_neg_cancel]
  · intro j
    have hj := congrFun h (.inr j)
    rw [incidencia_col] at hj
    simp only [Pi.neg_apply,masaCuadradaLinea,Sum.elim_inr] at hj
    simp only [mul_add,← sq,sum_add_distrib,hj,add_neg_cancel]

theorem residuo_ortogonal_torre {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (θ a : Fin n ⊕ Fin n → ℝ)
    (h : operadorIncidencia D *ᵥ θ = -masaCuadradaLinea D) :
    sumaCeldas (fun i j => D i j*(D i j+aditivoTorre θ i j)*aditivoTorre a i j)=0 := by
  obtain ⟨hr,hc⟩ := margenes_residuo_torre D θ h
  let w := fun i j => D i j*(D i j+aditivoTorre θ i j)
  change (∑ i, ∑ j, w i j*(a (.inl i)+a (.inr j)))=0
  simp only [mul_add,Finset.sum_add_distrib]
  rw [sum_comm (f:=fun i j => w i j*a (.inr j))]
  simp only [← sum_mul,w,hr,hc,zero_mul,sum_const_zero,add_zero]

/-- Identidad de Pitágoras en el espacio ponderado por las entradas de D, ap_identidad.tex:13–18. -/
theorem pitagoras_torre {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (θ a : Fin n ⊕ Fin n → ℝ)
    (h : operadorIncidencia D *ᵥ θ = -masaCuadradaLinea D) :
    sumaCeldas (fun i j => D i j*(D i j+aditivoTorre θ i j-aditivoTorre a i j)^2) =
    sumaCeldas (fun i j => D i j*(D i j+aditivoTorre θ i j)^2) +
    sumaCeldas (fun i j => D i j*(aditivoTorre a i j)^2) := by
  have hh := residuo_ortogonal_torre D θ a h
  have he (i j : Fin n) : D i j*(D i j+aditivoTorre θ i j-aditivoTorre a i j)^2 =
      D i j*(D i j+aditivoTorre θ i j)^2+D i j*(aditivoTorre a i j)^2-
      2*(D i j*(D i j+aditivoTorre θ i j)*aditivoTorre a i j) := by ring
  unfold sumaCeldas at *
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,hh,mul_zero,sub_zero]

/-- Diferencia de los dos coeficientes escritos por casillas, ap_identidad.tex:18–23. -/
theorem igualdad_coeficientes_torre {n : ℕ} (D W : Matrix (Fin n) (Fin n) ℝ)
    (θ p : Fin n ⊕ Fin n → ℝ) (h : operadorIncidencia D *ᵥ θ = -masaCuadradaLinea D) :
    let s := aditivoTorre θ
    let π := aditivoTorre p
    sumaCeldas (fun i j => 5/6*D i j^3 + D i j*(D i j+s i j)^2/2 -
      W i j*D i j*(D i j+s i j) - D i j^2/(2*n) + D i j^2*π i j/2 - D i j^2*W i j) =
    sumaCeldas (fun i j => 4/3*D i j^3-D i j*s i j^2/2 +
      (D i j*s i j+2*D i j^2)*(π i j-2*W i j-1/n)/2) := by
  dsimp only
  let a : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => θ (.inl i)-p (.inl i)/2+(1/2)/(n:ℝ)) (fun j => θ (.inr j)-p (.inr j)/2)
  have hh := residuo_ortogonal_torre D θ a h
  unfold sumaCeldas at *
  rw [← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib]
  convert hh using 2 with i
  apply sum_congr rfl
  intro j _
  simp only [aditivoTorre,a,Sum.elim_inl,Sum.elim_inr,div_mul_eq_div_div]
  ring

open scoped Matrix.Norms.L2Operator

noncomputable def potencialLinealTorre {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :=
  -((hessianoAjustado D)⁻¹ *ᵥ masaCuadradaLinea D)

private theorem gauge_incidencia {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    signoLinea ⬝ᵥ (operadorIncidencia D *ᵥ z)=0 := by
  simp only [dotProduct,Fintype.sum_sum_type,signoLinea,Sum.elim_inl,Sum.elim_inr,
    incidencia_fila,incidencia_col,one_mul,neg_one_mul,sum_neg_distrib]
  rw [sum_comm (f:=fun i j => D i j*aditivoTorre z i j)]
  abel

private theorem gauge_media {n : ℕ} (_hn : 0<n) (z : Fin n ⊕ Fin n → ℝ) :
    mediaSignada n *ᵥ z=fun a => signoLinea a*(signoLinea ⬝ᵥ z)/(2*n) := by
  ext a
  simp only [mulVec,dotProduct,mediaSignada,Matrix.of_apply,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem ecuacion_potencial_lineal_torre {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) :
    operadorIncidencia D *ᵥ potencialLinealTorre D = -masaCuadradaLinea D := by
  let z := potencialLinealTorre D
  have hdet := det_hessiano_pos_de_brecha D (sub_pos.mpr hg)
    (brecha_hessiano_ajustado hD (by linarith : ‖D-U n‖≤1-(1-‖D-U n‖)))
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
  rw [dotProduct_add,dotProduct_neg,hq,gauge_incidencia,zero_add,neg_zero,gauge_media hn] at h1
  let t := signoLinea ⬝ᵥ z
  change (∑ i, signoLinea i*(signoLinea i*t/(2*n)))=0 at h1
  have ht : t=0 := by
    simp [signoLinea,Fintype.sum_sum_type] at h1
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp [hn0] at h1
    nlinarith [show (0:ℝ)<n by exact_mod_cast hn]
  have hzero : mediaSignada n *ᵥ z=0 := by rw [gauge_media hn]; ext i; simp [show signoLinea ⬝ᵥ z=0 from ht]
  rw [hzero,add_zero] at hz
  exact hz

end Erdos725.Articulo1
