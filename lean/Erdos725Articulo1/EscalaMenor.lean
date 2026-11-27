import Erdos725Articulo1.LinealizacionMenor

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Constante para la norma del inverso en el escalado de un menor [ap_menores.tex:2–5]. -/
noncomputable def constanteEscala (M γ : ℝ) := 2*(1+2*Real.sqrt M/γ)^2

private theorem ecuacion_margen {n : ℕ} (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z : Fin n ⊕ Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    (defectoLinea P+jacobianoMargenes P *ᵥ z+restoMargenes P z) i =
      (∑ j, P i j*Real.exp (z i+z j))-1 + signoLinea i*((∑ j, signoLinea j*z j)/(2*n)) := by
  have hproj : (mediaSignada n *ᵥ z) i = signoLinea i*((∑ j, signoLinea j*z j)/(2*n)) := by
    simp only [mulVec,dotProduct,mediaSignada,Matrix.of_apply,← mul_div_assoc,mul_sum]
    simp only [div_mul_eq_mul_div,mul_assoc]
    rw [sum_div]
  have hdiag : (diagonal (defectoLinea P) *ᵥ z) i = defectoLinea P i*z i := by
    simp [mulVec,dotProduct,diagonal_apply,ite_mul]
  simp only [jacobianoMargenes,add_mulVec,one_mulVec,Pi.add_apply,hdiag,hproj]
  simp only [defectoLinea,restoMargenes,restoEscala,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_one,
    ← sum_mul,mulVec,dotProduct]
  ring

private theorem escalar_del_cero {k K : ℕ} (hk : 0<k) {D : Matrix (Fin K) (Fin K) ℝ}
    (f g : Fin k ↪ Fin K) (hp : ∀ i j, 0≤D i j) (z : Fin k ⊕ Fin k → ℝ)
    (hz : let P := masaBloque (D.submatrix f g)
      defectoLinea P+jacobianoMargenes P *ᵥ z+restoMargenes P z=0) :
    escalarMenor D f g (fun i => z (.inl i)) (fun j => z (.inr j)) ∈ doublyStochastic ℝ (Fin k) := by
  let P := masaBloque (D.submatrix f g)
  let Q := escalarMenor D f g (fun i => z (.inl i)) (fun j => z (.inr j))
  let t := (∑ j, signoLinea j*z j)/(2*k)
  have he (i : Fin k ⊕ Fin k) : (∑ j, P i j*Real.exp (z i+z j))-1+signoLinea i*t=0 :=
    (ecuacion_margen P z i).symm.trans (congrFun hz i)
  have hr (i : Fin k) : (∑ j, Q i j)-1+t=0 := by
    have hh := he (.inl i)
    simpa [P,Q,masaBloque,Fintype.sum_sum_type,signoLinea,escalarMenor,Real.exp_add,mul_left_comm,
      mul_assoc,mul_comm] using hh
  have hc (j : Fin k) : (∑ i, Q i j)-1-t=0 := by
    have hh := he (.inr j)
    simpa [P,Q,masaBloque,Fintype.sum_sum_type,signoLinea,escalarMenor,Real.exp_add,mul_left_comm,
      mul_assoc,mul_comm,sub_eq_add_neg] using hh
  have hsr := sum_congr (s₁:=univ) rfl (fun i _ => hr i)
  have hsc := sum_congr (s₁:=univ) rfl (fun j _ => hc j)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,mul_zero] at hsr hsc
  rw [sum_comm] at hsc
  have hkt : (k:ℝ)*t=0 := by linarith
  have ht : t=0 := (mul_eq_zero.mp hkt).resolve_left (by exact_mod_cast hk.ne')
  change Q ∈ doublyStochastic ℝ (Fin k)
  refine mem_doublyStochastic_iff_sum.mpr ⟨?_,fun i => by linarith [hr i],fun j => by linarith [hc j]⟩
  intro i j
  change 0 ≤ Real.exp _*D _ _*Real.exp _
  positivity [hp (f i) (g j)]

/-- Existencia de potenciales pequeños y escalado biestocástico [ap_menores.tex:2–52].
Se utiliza el inverso aproximado de los márgenes y el punto fijo sobre una bola cerrada. -/
theorem existe_escala_menor {k K r : ℕ} (hk : 0<k) (hK : K=k+r)
    {D : Matrix (Fin K) (Fin K) ℝ} (f g : Fin k ↪ Fin K) (hD : D ∈ doublyStochastic ℝ (Fin K))
    {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hu : ∀ i j, D i j ≤ M/K)
    (hg : γ≤1) (hgap : ‖D-U K‖ ≤ 1-γ) (hsize : 88*r*M*(constanteEscala M γ)^2 ≤ K) :
    ∃ z y : Fin k → ℝ, (∀ i, |z i|≤4*r*M*constanteEscala M γ/K) ∧
      (∀ j, |y j|≤4*r*M*constanteEscala M γ/K) ∧
      escalarMenor D f g z y ∈ doublyStochastic ℝ (Fin k) ∧
      (∀ i j, |Real.exp (z i+y j)-1|≤16*r*M*constanteEscala M γ/K) := by
  let P := masaBloque (D.submatrix f g)
  let H := (3:ℝ)/2+7*Real.sqrt M/γ
  let C := constanteEscala M γ
  let d := (r:ℝ)*M/K
  have hKr : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have hd : 0≤d := by dsimp [d]; positivity [zero_le_one.trans hM]
  have hH : 0≤H := by dsimp [H]; positivity
  have hsqrt : 1≤Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
  have ht : 1≤Real.sqrt M/γ := (one_le_div hγ).mpr (hg.trans hsqrt)
  have hCH : H≤C := by
    change 3/2+7*Real.sqrt M/γ ≤ 2*(1+2*Real.sqrt M/γ)^2
    rw [mul_div_assoc,mul_div_assoc]
    nlinarith [sq_nonneg (Real.sqrt M/γ)]
  have hC : 1≤C := by
    change 1≤2*(1+2*Real.sqrt M/γ)^2
    rw [mul_div_assoc]; nlinarith [sq_nonneg (Real.sqrt M/γ)]
  have hh : 88*d*C^2 ≤ 1 := by
    change 88*((r:ℝ)*M/K)*C^2 ≤ 1
    field_simp
    dsimp [C]
    linarith only [hsize]
  have hCd : d*C≤d*C^2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hC (by norm_num : (2:ℕ)≠0)) hd
  have hHd : H*d≤d*C^2 := (mul_le_mul_of_nonneg_right hCH hd).trans (by linarith only [hCd])
  have h2d : H^2*d≤d*C^2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hCH 2) hd
  obtain ⟨hpos,hsum,hdef⟩ := margenes_iniciales hK f g hD hu
  obtain ⟨T,hT,herr⟩ := inversa_aproximada_margenes hk hK f g hD hM hγ hu hg hgap
  have hv : ‖defectoLinea P‖≤d := (pi_norm_le_iff_of_nonneg hd).mpr hdef
  obtain ⟨w,hw,hroot⟩ := existe_cero_margenes P (jacobianoMargenes P) T (defectoLinea P) hd hH hv hpos hsum
    hT (fun i => (herr i).trans (by change 5*d*H≤_; nlinarith only [hHd,hh]))
    (by nlinarith only [hHd,hh]) (by nlinarith only [h2d,hh])
  have hfac : 2*H*d≤4*r*M*C/K := by
    change 2*H*d≤4*r*M*C/K
    rw [show 4*(r:ℝ)*M*C/K=4*C*d by dsimp [d]; ring]
    nlinarith [mul_le_mul_of_nonneg_right hCH hd,mul_nonneg hH hd]
  have hw' (i : Fin k ⊕ Fin k) : |w i|≤4*r*M*C/K := (norm_le_pi_norm w i).trans (hw.trans hfac)
  refine ⟨fun i => w (.inl i),fun j => w (.inr j),fun i => hw' _,fun j => hw' _,
    escalar_del_cero hk f g (fun _ _ => nonneg_of_mem_doublyStochastic hD) w hroot,?_⟩
  intro i j
  have hab : |w (.inl i)+w (.inr j)| ≤ 4*H*d := by
    apply (abs_add_le _ _).trans
    linarith [show |w (.inl i)|≤2*H*d from (norm_le_pi_norm w (.inl i)).trans hw,
      show |w (.inr j)|≤2*H*d from (norm_le_pi_norm w (.inr j)).trans hw]
  have hsmall : |w (.inl i)+w (.inr j)| ≤ 1 := hab.trans (by nlinarith only [hHd,hh])
  apply (Real.abs_exp_sub_one_le hsmall).trans
  change 2*|w (.inl i)+w (.inr j)| ≤ 16*r*M*C/K
  rw [show 16*(r:ℝ)*M*C/K=16*C*d by dsimp [d]; ring]
  nlinarith [mul_le_mul_of_nonneg_right hCH hd,mul_nonneg hH hd]

/-- Unicidad de la matriz biestocástica obtenida con potenciales reales [ap_menores.tex:10–12].
Se suman los productos de la variación de masa con el cambio del potencial. -/
theorem escala_menor_unica {k K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (f g : Fin k ↪ Fin K)
    (z y u v : Fin k → ℝ)
    (hQ : escalarMenor D f g z y ∈ doublyStochastic ℝ (Fin k))
    (hR : escalarMenor D f g u v ∈ doublyStochastic ℝ (Fin k)) :
    escalarMenor D f g z y = escalarMenor D f g u v := by
  let Q := escalarMenor D f g z y
  let R := escalarMenor D f g u v
  let a (i : Fin k) := u i-z i
  let b (j : Fin k) := v j-y j
  have he (i j : Fin k) : R i j=Real.exp (a i+b j)*Q i j := by
    change Real.exp (u i)*D (f i) (g j)*Real.exp (v j) =
      Real.exp (a i+b j)*(Real.exp (z i)*D (f i) (g j)*Real.exp (y j))
    rw [show u i=a i+z i by dsimp [a]; ring,show v j=b j+y j by dsimp [b]; ring]
    simp only [Real.exp_add]; ring
  obtain ⟨hq,hqr,hqc⟩ := mem_doublyStochastic_iff_sum.mp hQ
  obtain ⟨_,hrr,hrc⟩ := mem_doublyStochastic_iff_sum.mp hR
  let S (i j : Fin k) := (R i j-Q i j)*(a i+b j)
  have hpos (i j : Fin k) : 0≤S i j := by
    have ht : 0≤(Real.exp (a i+b j)-1)*(a i+b j) := by
      rcases le_total 0 (a i+b j) with h|h
      · exact mul_nonneg (sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr h)) h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by simpa using Real.exp_le_exp.mpr h)) h
    dsimp only [S]
    rw [he]
    nlinarith only [mul_nonneg (show 0≤Q i j from hq _ _) ht]
  have hs : ∑ i, ∑ j, S i j = 0 := by
    have hrow (i : Fin k) : ∑ j, (R i j-Q i j)*a i=0 := by
      rw [← sum_mul,sum_sub_distrib,show ∑ j, R i j=1 from hrr i,show ∑ j, Q i j=1 from hqr i,
        sub_self,zero_mul]
    have hcol (j : Fin k) : ∑ i, (R i j-Q i j)*b j=0 := by
      rw [← sum_mul,sum_sub_distrib,show ∑ i, R i j=1 from hrc j,show ∑ i, Q i j=1 from hqc j,
        sub_self,zero_mul]
    simp only [S,mul_add,sum_add_distrib,hrow,zero_add]
    rw [sum_comm]; simp only [hcol,sum_const_zero]
  change Q=R
  ext i j
  have hsrow := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => hpos i j))).mp hs i (mem_univ _)
  have hij := (sum_eq_zero_iff_of_nonneg (fun j _ => hpos i j)).mp hsrow j (mem_univ _)
  rcases mul_eq_zero.mp hij with h|h
  · exact (sub_eq_zero.mp h).symm
  · rw [he,h,Real.exp_zero,one_mul]

end Erdos725.Articulo1

