import Erdos725Articulo1.CorrigeRaices

open Finset Matrix
namespace Erdos725.Articulo1

private theorem jacobiano_accion {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (z : LineaT n→ℝ) (i : LineaT n) :
    (jacobianoMargenes (masaBloque P) *ᵥ z) i =
      (∑ j, masaBloque P i j*(z i+z j))+signoLinea i*((signoLinea ⬝ᵥ z)/(2*n)) := by
  let M := masaBloque P
  have hD : (diagonal (defectoLinea M) *ᵥ z) i=defectoLinea M i*z i := by
    simp [mulVec,dotProduct,diagonal_apply,ite_mul]
  have hπ : (mediaSignada n *ᵥ z) i=signoLinea i*((signoLinea ⬝ᵥ z)/(2*n)) := by
    simp only [mulVec,dotProduct,mediaSignada,Matrix.of_apply,← mul_div_assoc,mul_sum,div_mul_eq_mul_div,mul_assoc]
    rw [sum_div]
  change (jacobianoMargenes M *ᵥ z) i=_
  rw [jacobianoMargenes,add_mulVec,add_mulVec,add_mulVec]
  simp only [one_mulVec,Pi.add_apply,hD,hπ]
  simp only [mul_add,sum_add_distrib,← sum_mul,defectoLinea,M,mulVec,dotProduct]
  ring

/-- A partir de las masas aproximadas y de un inverso lineal aproximado, construye un
punto estacionario verdadero con potenciales y errores relativos cuantitativos. -/
theorem equilibra_masas_raiz {k : ℕ} (hk : 0<k) (P X : Matrix (Fin k) (Fin k) ℝ)
    (T : Matrix (LineaT k) (LineaT k) ℝ) {ε d b H : ℝ}
    (hd : 0≤d) (hH : 0≤H) (hb : 0≤b) (he0 : 0≤ε) (he : ε≤1/32)
    (hx : ∀ i j, 0≤X i j) (hε : ∀ i j, X i j≤ε)
    (hs : ∀ i, ∑ j, masaBloque X i j≤2)
    (hxp : ∀ i, ∑ j, |masaBloque X i j-masaBloque P i j|≤b)
    (hmar : ∀ i, |(∑ j, raizTorre (masaBloque X i j))-1|≤d)
    (hT : ∀ i, ∑ j, |T i j|≤H)
    (hJ : ∀ i, ∑ j, |(1-jacobianoMargenes (masaBloque P)*T) i j|≤1/4)
    (hR : 4*H*d≤1/2) (hsize : (4*(8*H*d+32*ε)+2*b)*H≤1/4) :
    ∃ (q : Matrix (Fin k) (Fin k) ℝ) (z : LineaT k→ℝ), q∈doublyStochastic ℝ (Fin k) ∧
      ‖z‖≤2*H*d ∧ ∀ i j, q i j<1/2 ∧
        q i j*(1-q i j)=X i j*Real.exp (z (.inl i)+z (.inr j)) ∧
        |q i j-raizTorre (X i j)|≤(12*H*d)*X i j := by
  let B := masaBloque X
  let A := masaBloque P
  let v (i : LineaT k) := (∑ j, raizTorre (B i j))-1
  have hv : ‖v‖≤d := (pi_norm_le_iff_of_nonneg hd).mpr hmar
  have hxB (i j : LineaT k) : 0≤B i j := by cases i <;> cases j <;> first | exact hx _ _ | exact le_rfl
  have heB (i j : LineaT k) : B i j≤ε := by cases i <;> cases j <;> first | exact hε _ _ | exact he0
  obtain ⟨z,hz,hl⟩ := resuelve_residuo_raices A B (jacobianoMargenes A) T v hd hH hb he0 he hxB heB hs hxp hv hT hJ hR hsize
  let R := 4*H*d
  have hR0 : 0≤R := by dsimp [R]; positivity
  have ht (a b : LineaT k) : |z a+z b|≤R := by
    apply (abs_add_le _ _).trans
    dsimp [R]
    nlinarith only [hz,show |z a|≤‖z‖ from norm_le_pi_norm z a,show |z b|≤‖z‖ from norm_le_pi_norm z b]
  let q := of (fun i j => raizTorre (X i j*Real.exp (z (.inl i)+z (.inr j))))
  let c := (signoLinea ⬝ᵥ z)/(2*k)
  have hroot0 : raizTorre 0=0 := by norm_num [raizTorre]
  have hline (i : LineaT k) : (∑ j, raizTorre (B i j*Real.exp (z i+z j)))-1+signoLinea i*c=0 := by
    have h := hl i
    change v i+(jacobianoMargenes (masaBloque P) *ᵥ z) i+_=0 at h
    rw [jacobiano_accion] at h
    simp only [sum_sub_distrib,v] at h
    dsimp only [A] at h
    change _-1+signoLinea i*((signoLinea ⬝ᵥ z)/(2*k))=0
    linarith only [h]
  have hr (i : Fin k) : (∑ j, q i j)-1+c=0 := by
    simpa [B,masaBloque,q,signoLinea,Fintype.sum_sum_type,hroot0] using hline (.inl i)
  have hc (j : Fin k) : (∑ i, q i j)-1-c=0 := by
    simpa [B,masaBloque,q,signoLinea,Fintype.sum_sum_type,hroot0,sub_eq_add_neg,add_comm] using hline (.inr j)
  have hsr := sum_congr (s₁:=univ) rfl (fun i _ => hr i)
  have hsc := sum_congr (s₁:=univ) rfl (fun i _ => hc i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,mul_one] at hsr hsc
  rw [sum_comm] at hsc
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have hc0 := (mul_eq_zero.mp (show (k:ℝ)*c=0 by linarith)).resolve_left hk0
  have hq (i j) : 0≤q i j ∧ q i j<1/2 ∧ q i j*(1-q i j)=X i j*Real.exp (z (.inl i)+z (.inr j)) := by
    have hxp2 : Real.exp (z (.inl i)+z (.inr j))≤2 := by
      have hh := Real.abs_exp_sub_one_le ((ht (.inl i) (.inr j)).trans (by linarith : R≤1))
      linarith [(abs_le.mp hh).2,ht (.inl i) (.inr j)]
    have hsmall := mul_le_mul (hε i j) hxp2 (Real.exp_pos _).le he0
    have hh := raiz_torre_datos (mul_nonneg (hx i j) (Real.exp_pos _).le) (by linarith : X i j*Real.exp (z (.inl i)+z (.inr j))≤1/16)
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  refine ⟨q,z,mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (hq i j).1,fun i => by linarith [hr i],
    fun j => by linarith [hc j]⟩,hz,?_⟩
  intro i j
  refine ⟨(hq i j).2.1,(hq i j).2.2,?_⟩
  let s := z (.inl i)+z (.inr j)
  have hrest := resto_torre_lipschitz (hx i j) (hε i j) he (ht (.inl i) (.inr j))
    (t:=0) (by simpa using hR0) hR
  simp only [Real.exp_zero,mul_one,mul_zero,sub_zero] at hrest
  have hlin : |X i j*s|≤X i j*R := by
    rw [abs_mul,abs_of_nonneg (hx _ _)]
    exact mul_le_mul_of_nonneg_left (ht _ _) (hx i j)
  have hval : q i j-raizTorre (X i j)=(raizTorre (X i j*Real.exp s)-X i j*s-raizTorre (X i j))+X i j*s := by dsimp [q,s]; ring
  rw [hval]
  apply (abs_add_le _ _).trans
  have hsmall : 2*R+32*ε≤2 := by linarith
  have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hsmall (hx i j)) (ht (.inl i) (.inr j))
    (abs_nonneg _) (by positivity [hx i j] : 0≤X i j*2)
  change _≤ (12*H*d)*X i j
  nlinarith only [hrest,hlin,hbound,show R=4*H*d from rfl]

end Erdos725.Articulo1
