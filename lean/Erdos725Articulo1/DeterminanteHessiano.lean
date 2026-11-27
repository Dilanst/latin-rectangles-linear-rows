import Erdos725Articulo1.PerturbacionHessiano

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

noncomputable def valorIncidencia {n : ℕ} (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (i j : Fin n) := G (.inl i) (.inl i)+G (.inr j) (.inr j)+G (.inl i) (.inr j)+G (.inr j) (.inl i)

/-- Término lineal exacto en la variación del determinante [ap_delta.tex:69–72]. -/
theorem traza_lineal_hessiano {n : ℕ} (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (d : Matrix (Fin n) (Fin n) ℝ) :
    (G*cambioHessiano d).trace=∑ i, ∑ j, d i j*valorIncidencia G i j := by
  change (∑ u, ∑ v, G u v*(diagonal (fun a => ∑ t, masaBloque d a t) v u+masaBloque d v u))=_
  simp only [mul_add,sum_add_distrib]
  have he (u : Fin n ⊕ Fin n) : (∑ v, G u v*diagonal (fun a => ∑ t, masaBloque d a t) v u)=
      G u u*(∑ t, masaBloque d u t) := by simp [diagonal_apply,mul_ite]
  simp_rw [he]
  simp only [Fintype.sum_sum_type,masaBloque,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Matrix.zero_apply,transpose_apply,mul_zero,sum_const_zero,zero_add,add_zero,mul_sum]
  rw [sum_comm (f:=fun j i => G (.inr j) (.inr j)*d i j),
    sum_comm (f:=fun j i => G (.inr j) (.inl i)*d i j)]
  simp only [valorIncidencia,mul_add,sum_add_distrib]
  simp_rw [mul_comm (d _ _)]
  ring

/-- Desarrollo cuadrático del determinante ajustado con resto explícito de orden n⁻².
Las constantes A, H y V controlan las entradas del núcleo, la norma del inverso y las
variaciones de los pesos, respectivamente [ap_delta.tex:54–72]. -/
theorem expansion_det_hessiano {n : ℕ} (hn : 0<n)
    (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (d : Matrix (Fin n) (Fin n) ℝ)
    {A H V : ℝ} (hA : 0≤A) (hH : 0≤H) (hV : 0≤V) (hGn : ‖G‖≤H)
    (hG : ∀ i j, |(G-1) i j|≤A/n) (hd : ∀ i j, |d i j|≤V/(n:ℝ)^2) (hsize : 4*H*V≤n) :
    |Real.log (1+G*cambioHessiano d).det-(∑ i, ∑ j, d i j*valorIncidencia G i j)+
      (∑ i, (cambioHessiano d i i)^2)/2|≤
      (32*(H*V)^3+(2+8*A+8*A^2)*V^2)/(n:ℝ)^2 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let E := cambioHessiano d
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hE := datos_cambio_hessiano d (div_nonneg hV (sq_nonneg _)) hd
  have hnorm : ‖G*E‖≤2*H*V/n := calc
    _ ≤ ‖G‖*‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ H*(2*n*(V/(n:ℝ)^2)) := mul_le_mul hGn hE.2.2.2 (norm_nonneg _) hH
    _ = _ := by field_simp
  have hs : ‖G*E‖≤1/2 := hnorm.trans ((div_le_iff₀ hnR).mpr (by linarith))
  have hL := resto_logdet_cuadratico (G*E) hs
  have htr := traza_cuadratica_hessiano (G-1) E (div_nonneg hA hnR.le)
    (show 0≤2*n*(V/(n:ℝ)^2) by positivity) (div_nonneg hV (sq_nonneg _)) hG hE.2.2.1 hE.1
  rw [add_sub_cancel] at htr
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at hL htr
  have hL' : |Real.log (1+G*E).det-(G*E).trace/1+((G*E)^2).trace/2|≤32*(H*V)^3/(n:ℝ)^2 := by
    rw [div_one]
    apply hL.trans
    calc
      _ ≤ 2*((n:ℝ)+n)*(2*H*V/n)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 3) (by positivity)
      _ = _ := by field_simp; ring
  have ht' : |((G*E)^2).trace-∑ i,(E i i)^2|≤(4+16*A+16*A^2)*V^2/(n:ℝ)^2 := by
    apply htr.trans_eq
    field_simp; ring
  rw [← traza_lineal_hessiano]
  change |Real.log (1+G*E).det-(G*E).trace+(∑ i,(E i i)^2)/2|≤_
  rw [div_one] at hL'
  rw [add_div]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hL').1,(abs_le.mp hL').2,(abs_le.mp ht').1,(abs_le.mp ht').2,
    show (4+16*A+16*A^2)*V^2/(n:ℝ)^2=2*((2+8*A+8*A^2)*V^2/(n:ℝ)^2) by ring]

end Erdos725.Articulo1

