import Erdos725Articulo1.EcuacionTorre

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private noncomputable def residuoPunto {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) :=
  ∑ j, (raizTorre (P i j*Real.exp (z i+z j))-P i j*(z i+z j)-P i j)

private theorem residuo_punto_cero {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    {ε : ℝ} (hε : 0≤ε) (hsm : ε≤1/32) (hp : ∀ i j, 0≤P i j) (hu : ∀ i j, P i j≤ε)
    (hs : ∀ i, ∑ j, P i j=1) : ‖residuoPunto P 0‖≤4*ε := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [residuoPunto,Pi.zero_apply,add_zero,Real.exp_zero,mul_one,mul_zero,sub_zero,Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, P i j*(4*ε) := sum_le_sum fun j _ => by
      have h := (raiz_torre_datos (hp i j) ((hu i j).trans (by linarith))).2.2.2.2
      nlinarith only [h,mul_le_mul_of_nonneg_left (hu i j) (hp i j)]
    _ = _ := by rw [← sum_mul,hs,one_mul]

private theorem residuo_punto_lipschitz {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    {ε R : ℝ} (hε : 0≤ε) (hsm : ε≤1/32) (hR : R≤1/2)
    (hp : ∀ i j, 0≤P i j) (hu : ∀ i j, P i j≤ε) (hs : ∀ i, ∑ j, P i j=1)
    {z w : ι → ℝ} (hz : 2*‖z‖≤R) (hw : 2*‖w‖≤R) :
    ‖residuoPunto P z-residuoPunto P w‖ ≤ 2*(2*R+32*ε)*‖z-w‖ := by
  have hR0 : 0≤R := le_trans (by positivity) hz
  have hab (u : ι → ℝ) (i j : ι) : |u i+u j|≤2*‖u‖ := by
    apply (abs_add_le _ _).trans
    linarith [show |u i|≤‖u‖ from norm_le_pi_norm u i,show |u j|≤‖u‖ from norm_le_pi_norm u j]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,Real.norm_eq_abs,residuoPunto,← sum_sub_distrib,sub_sub_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, P i j*(2*(2*R+32*ε)*‖z-w‖) := by
      apply sum_le_sum
      intro j _
      apply (resto_torre_lipschitz (hp i j) (hu i j) hsm ((hab z i j).trans hz) ((hab w i j).trans hw) hR).trans
      have hd : |(z i+z j)-(w i+w j)| ≤ 2*‖z-w‖ := by
        rw [show (z i+z j)-(w i+w j)=(z-w) i+(z-w) j by simp; ring]
        exact hab (z-w) i j
      exact (mul_le_mul_of_nonneg_left hd (by positivity [hp i j])).trans_eq (by ring)
    _ = _ := by rw [← sum_mul,hs,one_mul]

private theorem escala_punto_raiz {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ doublyStochastic ℝ (Fin n))
    (z : Fin n ⊕ Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    (((1+masaBloque D+mediaSignada n) *ᵥ z+residuoPunto (masaBloque D) z) : Fin n ⊕ Fin n → ℝ) i =
      (∑ j, raizTorre (masaBloque D i j * Real.exp (z i+z j)))-1+
      signoLinea i*((∑ t, signoLinea t*z t)/(2*n)) := by
  have hs (j : Fin n ⊕ Fin n) : ∑ t, masaBloque D j t=1 := by
    obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
    cases j <;> simp [masaBloque,Fintype.sum_sum_type,hr,hc]
  have hproj : (mediaSignada n *ᵥ z) i = signoLinea i*((∑ t, signoLinea t*z t)/(2*n)) := by
    simp only [mulVec,dotProduct,mediaSignada,Matrix.of_apply,← mul_div_assoc,mul_sum,div_mul_eq_mul_div,mul_assoc]
    rw [sum_div]
  simp only [add_mulVec,one_mulVec,Pi.add_apply,hproj]
  simp only [residuoPunto,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hs,one_mul,mulVec,dotProduct]
  ring

/-- Existencia del punto de torres en toda la clase con umbral explícito; las constantes
del resto se dan para esta prueba por contracción [ap_punto.tex:15–65]. -/
theorem existe_punto_torre_clase {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (hu : ∀ i j, D i j≤M/n) (hg : γ≤1) (hgap : ‖D-U n‖≤1-γ) :
    let H := 3/2+7*Real.sqrt M/γ
    1024*H^2*M ≤ n →
    ∃ p : Matrix (Fin n) (Fin n) ℝ, PuntoTorre D p ∧ (∀ q, PuntoTorre D q → q=p) ∧
      (∀ i j, p i j≤3*M/(2*n)) ∧
      (∀ i j, |p i j-D i j|≤D i j*((16+32*H)*M/n)) ∧
      (∀ z, (88/100)*γ*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado (p.map pesoTorre)) z) ∧
      ∃ x y : Fin n → ℝ, (∀ i, |x i|≤8*H*M/n) ∧ (∀ j, |y j|≤8*H*M/n) ∧
        ∀ i j, p i j*(1-p i j)=D i j*Real.exp (x i+y j) := by
  let H := (3:ℝ)/2+7*Real.sqrt M/γ
  let ε := M/(n:ℝ)
  let R := 16*H*ε
  let P := masaBloque D
  change 1024*H^2*M≤(n:ℝ) → _
  intro hsize
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hH : 1≤H := by dsimp [H]; linarith [show 0≤7*Real.sqrt M/γ by positivity]
  have hH0 := zero_le_one.trans hH
  have hε : 0≤ε := div_nonneg (zero_le_one.trans hM) hn0.le
  have hs0 : H^2*ε ≤ 1/1024 := by
    change H^2*(M/n)≤_
    rw [← mul_div_assoc,div_le_iff₀ hn0]
    linarith only [hsize]
  have he0 : ε≤H*ε := by nlinarith [mul_le_mul_of_nonneg_right hH hε]
  have hh0 : H*ε≤H^2*ε := mul_le_mul_of_nonneg_right (le_self_pow₀ hH (by norm_num : (2:ℕ)≠0)) hε
  have he1 : ε≤1/32 := by linarith
  have hR : R≤1/2 := by dsimp [R]; linarith
  obtain ⟨hd,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hp (i j : Fin n ⊕ Fin n) : 0≤P i j := by cases i <;> cases j <;> first | exact hd _ _ | exact le_rfl
  have hpu (i j : Fin n ⊕ Fin n) : P i j≤ε := by cases i <;> cases j <;> first | exact hu _ _ | exact hε
  have hs (i : Fin n ⊕ Fin n) : ∑ j, P i j=1 := by cases i <;> simp [P,masaBloque,Fintype.sum_sum_type,hr,hc]
  obtain ⟨T,hJT,hT⟩ := inversa_margenes_completos hn hD hM hγ hu hg hgap
  let F (u : Fin n ⊕ Fin n → ℝ) := -residuoPunto P (T *ᵥ u)
  have hF0 : ‖F 0‖≤4*ε := by
    simpa [F] using residuo_punto_cero P hε he1 hp hpu hs
  have hmul (u : Fin n ⊕ Fin n → ℝ) : ‖T *ᵥ u‖≤H*‖u‖ := norma_accion_por_filas T hH0 hT u
  have hTu {u : Fin n ⊕ Fin n → ℝ} (h : ‖u‖≤2*(4*ε)) : 2*‖T *ᵥ u‖≤R := by
    dsimp [R]; nlinarith [hmul u,mul_le_mul_of_nonneg_left h hH0]
  have hL (u w : Fin n ⊕ Fin n → ℝ) (hu' : ‖u‖≤2*(4*ε)) (hw' : ‖w‖≤2*(4*ε)) :
      ‖F u-F w‖≤(1/2:ℝ)*‖u-w‖ := by
    have hh := residuo_punto_lipschitz P hε he1 hR hp hpu hs (hTu hu') (hTu hw')
    change ‖-residuoPunto P (T *ᵥ u) - -residuoPunto P (T *ᵥ w)‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev]
    rw [← mulVec_sub] at hh
    have bound : 2*(2*R+32*ε)*H≤1/2 := by dsimp [R]; nlinarith only [hs0,hh0]
    apply hh.trans
    exact (mul_le_mul_of_nonneg_left (hmul _) (by dsimp [R]; positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  obtain ⟨u,hu',hfix⟩ := cero_por_contraccion F (by positivity) hF0 hL
  let z := T *ᵥ u
  have hw := hTu hu'
  have heq : (1+P+mediaSignada n)*ᵥ z+residuoPunto P z=0 := by
    dsimp only [z]
    rw [mulVec_mulVec,show (1+P+mediaSignada n)*T=1 from hJT,one_mulVec]
    exact eq_neg_iff_add_eq_zero.mp hfix.symm
  let p : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => raizTorre (D i j*Real.exp (z (.inl i)+z (.inr j)))
  have hab (i j : Fin n ⊕ Fin n) : |z i+z j|≤R := by
    apply (abs_add_le _ _).trans
    linarith [show |z i|≤‖z‖ from norm_le_pi_norm z i,show |z j|≤‖z‖ from norm_le_pi_norm z j,show 2*‖z‖≤R from hw]
  have hex (i j : Fin n) : |Real.exp (z (.inl i)+z (.inr j))-1|≤2*R :=
    (Real.abs_exp_sub_one_le ((hab _ _).trans (by linarith))).trans (by linarith [hab (.inl i) (.inr j)])
  have hsmall (i j : Fin n) : D i j*Real.exp (z (.inl i)+z (.inr j))≤2*D i j := by
    nlinarith [mul_le_mul_of_nonneg_left (show Real.exp (z (.inl i)+z (.inr j))≤2 from by linarith [(abs_le.mp (hex i j)).2]) (hd i j)]
  have hdato (i j : Fin n) := raiz_torre_datos (mul_nonneg (hd i j) (Real.exp_pos (z (.inl i)+z (.inr j))).le)
    (le_trans (hsmall i j) (by linarith [show D i j≤ε from hu i j]))
  have hdiff (i j : Fin n) : |p i j-D i j|≤D i j*(16*ε+2*R) := by
    let t := D i j*Real.exp (z (.inl i)+z (.inr j))
    have hsq : |p i j-t|≤4*t^2 := (hdato i j).2.2.2.2
    have hlow : 0≤t := mul_nonneg (hd i j) (Real.exp_pos _).le
    have herr : |t-D i j|≤D i j*(2*R) := by
      rw [show t-D i j=D i j*(Real.exp (z (.inl i)+z (.inr j))-1) by dsimp [t]; ring,abs_mul,abs_of_nonneg (hd i j)]
      exact mul_le_mul_of_nonneg_left (hex i j) (hd i j)
    have htε : t≤2*ε := (hsmall i j).trans (mul_le_mul_of_nonneg_left (hu i j) (by norm_num))
    have hsq' := mul_le_mul (hsmall i j) htε hlow (by positivity [hd i j])
    have htri := abs_add_le (p i j-t) (t-D i j)
    rw [sub_add_sub_cancel] at htri
    nlinarith only [htri,hsq,herr,show t*t≤2*D i j*(2*ε) from hsq']
  have hsmall' : 16*ε+2*R≤12/100 := by dsimp [R]; linarith
  let g := (∑ j, signoLinea j*z j)/(2*n)
  have hrow (i : Fin n) : (∑ j, p i j)-1+g=0 := by
    have hh := (escala_punto_raiz hD z (.inl i)).symm.trans (congrFun heq (.inl i))
    simpa [p,P,Fintype.sum_sum_type,masaBloque,signoLinea,show raizTorre 0=0 by norm_num [raizTorre],g] using hh
  have hcol (j : Fin n) : (∑ i, p i j)-1-g=0 := by
    have hh := (escala_punto_raiz hD z (.inr j)).symm.trans (congrFun heq (.inr j))
    simpa [p,P,Fintype.sum_sum_type,masaBloque,signoLinea,show raizTorre 0=0 by norm_num [raizTorre],g,
      sub_eq_add_neg,add_comm] using hh
  have hsr := sum_congr (s₁:=univ) rfl (fun i _ => hrow i)
  have hsc := sum_congr (s₁:=univ) rfl (fun j _ => hcol j)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_zero] at hsr hsc
  rw [sum_comm] at hsc
  have hg0 : g=0 := (mul_eq_zero.mp (show (n:ℝ)*g=0 by linarith)).resolve_left hn0.ne'
  have hpd : p∈doublyStochastic ℝ (Fin n) := mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j => (hdato i j).1,fun i => by linarith [hrow i],fun j => by linarith [hcol j]⟩
  have hpoint : PuntoTorre D p := ⟨hpd,fun i j => (hdato i j).2.1,fun i => z (.inl i),fun j => z (.inr j),
    fun i j => (hdato i j).2.2.1⟩
  refine ⟨p,hpoint,fun q hq => punto_torre_unico hq hpoint,?_,?_,?_,?_⟩
  · intro i j
    have h := mul_le_mul_of_nonneg_left hsmall' (hd i j)
    have hu' : D i j≤ε := hu i j
    change p i j≤3*M/(2*n)
    rw [show 3*M/(2*(n:ℝ))=(3/2)*ε by dsimp [ε]; ring]
    linarith [(abs_le.mp (hdiff i j)).2]
  · intro i j
    apply (hdiff i j).trans_eq
    dsimp only [R,ε]; ring
  · intro x
    apply brecha_hessiano_por_pesos hD hgap (by norm_num) (by norm_num)
    intro i j
    change (88/100)*D i j≤pesoTorre (p i j)
    apply le_trans _ (pesos_torre_ge (hdato i j).2.1)
    change (88/100)*D i j≤p i j
    linarith only [(abs_le.mp (hdiff i j)).1,mul_le_mul_of_nonneg_left hsmall' (hd i j)]
  · have hnorm (i : Fin n ⊕ Fin n) : |z i|≤8*H*M/n := by
      apply (show |z i|≤‖z‖ from norm_le_pi_norm z i).trans
      change 2*‖z‖≤16*H*(M/n) at hw
      rw [show 8*H*M/(n:ℝ)=8*H*(M/n) by ring]
      linarith only [hw]
    exact ⟨fun i => z (.inl i),fun j => z (.inr j),fun i => hnorm _,fun j => hnorm _,fun i j => (hdato i j).2.2.1⟩

/-- Invariancia del punto estacionario ante el escalado positivo de filas y columnas. -/
theorem punto_torre_de_escalado {n : ℕ} {D w p : Matrix (Fin n) (Fin n) ℝ}
    (a b : Fin n → ℝ) (hs : ∀ i j, D i j=w i j*Real.exp (a i+b j))
    (hp : PuntoTorre D p) : PuntoTorre w p := by
  obtain ⟨hds,hsmall,z,y,he⟩ := hp
  refine ⟨hds,hsmall,fun i => a i+z i,fun j => b j+y j,?_⟩
  intro i j
  rw [he,hs,mul_assoc,← Real.exp_add]
  ring_nf

end Erdos725.Articulo1

