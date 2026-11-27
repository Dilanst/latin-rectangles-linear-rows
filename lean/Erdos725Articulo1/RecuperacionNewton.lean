import Erdos725Articulo1.NewtonDeLineas

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

theorem bloque_pesos_newton {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (a : ℝ→ℝ) (ha : a 0=0)
    (i j : Fin n ⊕ Fin n) : masaBloque (D.map a) i j=a (masaBloque D i j) := by
  cases i <;> cases j <;> simp [masaBloque,ha]

private theorem ecuacion_linea_newton {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (a : ℝ→ℝ) (ha : a 0=0) (z : Fin n ⊕ Fin n→ℝ)
    (i : Fin n ⊕ Fin n) :
    (hessianoAjustado (D.map a)*ᵥz+restoLineaNewton (masaBloque D) a z) i=
      (∑ j, raizTorre (masaBloque D i j*Real.exp (z i+z j)))-1+
      signoLinea i*((∑ j, signoLinea j*z j)/(2*n)) := by
  have hs (i : Fin n ⊕ Fin n) : ∑ j,masaBloque D i j=1 := by
    obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
    cases i <;> simp [masaBloque,Fintype.sum_sum_type,hr,hc]
  have hm : (mediaSignada n*ᵥz) i=signoLinea i*((∑ j,signoLinea j*z j)/(2*n)) := by
    simp only [mulVec,dotProduct,mediaSignada,Matrix.of_apply,← mul_div_assoc,mul_sum,div_mul_eq_mul_div,mul_assoc]
    rw [sum_div]
  simp only [hessianoAjustado,add_mulVec,Pi.add_apply,hm]
  rw [show (diagonal (fun i => ∑ j, masaBloque (D.map a) i j)*ᵥ z) i=(∑ j, masaBloque (D.map a) i j)*z i by
    simp [Matrix.mulVec,dotProduct,diagonal_apply,ite_mul]]
  simp only [mulVec,dotProduct,restoLineaNewton,bloque_pesos_newton D a ha,
    mul_add,sum_sub_distrib,sum_add_distrib,hs,← sum_mul]
  ring

theorem matriz_raiz_de_newton {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (a : ℝ→ℝ) (ha : a 0=0) (z : Fin n ⊕ Fin n→ℝ)
    (hz : hessianoAjustado (D.map a)*ᵥz+restoLineaNewton (masaBloque D) a z=0)
    (hp : ∀ i j, D i j*Real.exp (z (.inl i)+z (.inr j))≤1/16) :
    let p := Matrix.of (fun i j => raizTorre (D i j*Real.exp (z (.inl i)+z (.inr j))))
    PuntoTorre D p := by
  let p := Matrix.of (fun i j => raizTorre (D i j*Real.exp (z (.inl i)+z (.inr j))))
  let g := (∑ j, signoLinea j*z j)/(2*n)
  have hrow (i : Fin n) : (∑ j, p i j)-1+g=0 := by
    have hh := (ecuacion_linea_newton D hD a ha z (.inl i)).symm.trans (congrFun hz (.inl i))
    simpa [p,Fintype.sum_sum_type,masaBloque,signoLinea,show raizTorre 0=0 by norm_num [raizTorre],g] using hh
  have hcol (j : Fin n) : (∑ i, p i j)-1-g=0 := by
    have hh := (ecuacion_linea_newton D hD a ha z (.inr j)).symm.trans (congrFun hz (.inr j))
    simpa [p,Fintype.sum_sum_type,masaBloque,signoLinea,show raizTorre 0=0 by norm_num [raizTorre],g,
      sub_eq_add_neg,add_comm] using hh
  have hsr := sum_congr (s₁:=univ) rfl (fun i _ => hrow i)
  have hsc := sum_congr (s₁:=univ) rfl (fun j _ => hcol j)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_zero] at hsr hsc
  rw [sum_comm] at hsc
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hg0 : g=0 := (mul_eq_zero.mp (show (n:ℝ)*g=0 by linarith)).resolve_left hn'
  have hdata (i j) := raiz_torre_datos (mul_nonneg (show 0≤D i j from nonneg_of_mem_doublyStochastic hD)
    (Real.exp_pos (z (.inl i)+z (.inr j))).le) (hp i j)
  exact ⟨mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (hdata i j).1,fun i => by linarith [hrow i],
    fun j => by linarith [hcol j]⟩,fun i j => (hdata i j).2.1,fun i => z (.inl i),fun j => z (.inr j),
    fun i j => (hdata i j).2.2.1⟩

theorem parametros_newton_original {n : ℕ} (hn : 0<n) {M γ : ℝ} (hM : 1≤M)
    (hγ : 0<γ) (hg : γ≤1) :
    let H := 1+(1+(3/2)*Real.sqrt M)/γ
    let ε := M/(n:ℝ)
    max (11*H^2*M) (34*H*M)≤n →
      7/2≤H ∧ 0≤ε ∧ ε≤1/119 ∧ 11*H^2*ε≤1 ∧ (206/100)*H*ε≤1/16 := by
  let H := 1+(1+(3/2)*Real.sqrt M)/γ
  let ε := M/(n:ℝ)
  have hm : 1≤Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
  have ha : 0≤1+(3/2)*Real.sqrt M := by positivity
  have hH : 7/2≤H := by
    have hx : 1+(3/2)*Real.sqrt M ≤ (1+(3/2)*Real.sqrt M)/γ :=
      (le_div_iff₀ hγ).mpr (mul_le_of_le_one_right ha hg)
    dsimp [H]; linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have he : 0≤ε := div_nonneg (zero_le_one.trans hM) hn0.le
  dsimp only
  intro h
  have h11 := (le_max_left (11*H^2*M) (34*H*M)).trans h
  have h34 := (le_max_right (11*H^2*M) (34*H*M)).trans h
  have h11' : 11*H^2*ε≤1 := by dsimp [ε]; rw [← mul_div_assoc,div_le_one hn0]; exact h11
  have h34' : 34*H*ε≤1 := by dsimp [ε]; rw [← mul_div_assoc,div_le_one hn0]; exact h34
  refine ⟨hH,he,?_,h11',by linarith only [h34']⟩
  nlinarith only [mul_le_mul_of_nonneg_right hH he,h34']

end Erdos725.Articulo1
