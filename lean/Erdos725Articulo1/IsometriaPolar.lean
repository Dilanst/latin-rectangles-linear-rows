import Erdos725Articulo1.MomentosPolares

open Finset ComplexConjugate Matrix

namespace Erdos725.Articulo1

variable {K : ℕ}

/-- Las columnas son ortogonales y sus normas cuadradas son los pesos σ. -/
def GramPolar (A : Fin K→Fin K→ℝ) (σ : Fin K→ℝ) :=
  ∀ l m, ∑ i, A i l*A i m = if l=m then σ l else 0

private theorem norma_al_cuadrado (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z*conj z := by
  rw [Complex.sq_norm,Complex.mul_conj]

theorem isometria_polar (A : Fin K→Fin K→ℝ) (σ : Fin K→ℝ) (h : GramPolar A σ) (Z : Fin K→ℂ) :
    (∑ i, ‖∑ l, (A i l:ℂ)*Z l‖^2) = ∑ l, σ l*‖Z l‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,norma_al_cuadrado,map_sum,map_mul,Complex.conj_ofReal]
  have he (i : Fin K) : (∑ l, (A i l:ℂ)*Z l)*(∑ m, (A i m:ℂ)*conj (Z m)) =
      ∑ l, ∑ m, ((A i l:ℂ)*A i m)*(Z l*conj (Z m)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  simp_rw [← sum_mul]
  have hc (m : Fin K) : (∑ i, (A i l : ℂ)*A i m) = if l=m then (σ l : ℂ) else 0 := by
    have e := congrArg Complex.ofReal (h l m)
    simpa [apply_ite Complex.ofReal] using e
  simp_rw [hc,ite_mul,zero_mul]
  simp

theorem centra_forma_polar (A : Fin K→Fin K→ℝ) (hc : ∀ l, ∑ i, A i l=0) (Z : Fin K→ℂ) :
    ∑ i, ∑ l, (A i l:ℂ)*Z l=0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  rw [← sum_mul,← Complex.ofReal_sum,hc,Complex.ofReal_zero,zero_mul]

theorem energia_coordenada_polar (w : EspacioPolar K) (hv : ∀ i, 0≤w.1 i) (i : Fin K) :
    ‖coordenadaPolar w i‖^2 = w.1 i := by
  simp [coordenadaPolar,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hv i)]

theorem gramPolar_de_matriz (A : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ)
    (h : Aᵀ*A=Matrix.diagonal σ) : GramPolar A σ := by
  intro l m
  exact congrFun (congrFun h l) m

theorem centro_factor_polar (A B b : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K→ℝ)
    (hAB : A*Bᵀ=b) (hA : Aᵀ*A=Matrix.diagonal σ) (hB : Bᵀ*B=Matrix.diagonal σ)
    (h : ∀ i, ∑ j, b i j=0) (l : Fin K) : ∑ i, B i l=0 := by
  have hb : b *ᵥ (fun _ => 1) = 0 := by
    funext i
    simpa [Matrix.mulVec,dotProduct] using h i
  have he : (Matrix.diagonal σ*Bᵀ) *ᵥ (fun _ => 1) = 0 := by
    rw [← hA,Matrix.mul_assoc,hAB,← Matrix.mulVec_mulVec,hb,Matrix.mulVec_zero]
  rw [← Matrix.mulVec_mulVec] at he
  have hel := congrFun he l
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul] at hel
  rcases hel with hσ | hh
  · have hz : ∑ i, (B i l)^2=0 := by
      simpa [pow_two,hσ] using gramPolar_de_matriz B σ hB l l
    apply sum_eq_zero
    intro i _
    have h1 := single_le_sum (f:=fun j => (B j l)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    nlinarith only [h1,hz,sq_nonneg (B i l)]
  · exact hh

end Erdos725.Articulo1
