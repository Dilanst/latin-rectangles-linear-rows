import Erdos725Articulo1.MomentosPolares
import Erdos725Articulo1.EmparejamientosPolares

open MeasureTheory ProbabilityTheory AddCircle ComplexConjugate Finset

namespace Erdos725.Articulo1

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

noncomputable def mixtoPolar {K : ℕ} (a b : Fin K→ℕ) (w : EspacioPolar K) : ℂ :=
  ∏ i, (coordenadaPolar w i)^a i * conj ((coordenadaPolar w i)^b i)

theorem integrable_mixtoPolar {K : ℕ} (a b : Fin K→ℕ) : Integrable (mixtoPolar a b) (leyPolar K) := by
  let v := fun (r : Fin K→ℝ) => ∏ i, (Real.sqrt (r i))^(a i+b i)
  have he (w : EspacioPolar K) : ‖mixtoPolar a b w‖ = v w.1 := by
    unfold mixtoPolar v
    rw [norm_prod]
    apply prod_congr rfl
    intro i _
    simp [coordenadaPolar,norm_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),pow_add]
  have hn : ∫ w, ‖mixtoPolar a b w‖ ∂leyPolar K =
      ∏ i, Real.Gamma ((a i+b i)/2+1) := by
    simp_rw [he]
    unfold leyPolar
    rw [integral_fun_fst]
    simp only [probReal_univ,one_smul]
    unfold v leyRadios
    rw [integral_fintype_prod_eq_prod (fun i (r : ℝ) => Real.sqrt r^(a i+b i))]
    simp_rw [momento_raiz_exponencial]
    simp only [Nat.cast_add]
  have hm : Measurable (mixtoPolar a b) := by
    unfold mixtoPolar coordenadaPolar
    fun_prop
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  by_contra h
  rw [integral_undef h] at hn
  exact (prod_pos (fun i _ => Real.Gamma_pos_of_pos (by positivity))).ne hn

variable {α β : Type*} [Fintype α] [Fintype β] {K : ℕ}

noncomputable def formaPolar (P : α→Fin K→ℂ) (w : EspacioPolar K) (i : α) : ℂ :=
  ∑ l, P i l*coordenadaPolar w l

theorem expansion_formas_polares [DecidableEq α] [DecidableEq β] (P : α→Fin K→ℂ) (Q : β→Fin K→ℂ) (w : EspacioPolar K) :
    (∏ i, formaPolar P w i)*(∏ j, conj (formaPolar Q w j)) =
      ∑ f : α→Fin K, ∑ g : β→Fin K,
        ((∏ i, P i (f i))*(∏ j, conj (Q j (g j))))*
          mixtoPolar (multiplicidadPolar f) (multiplicidadPolar g) w := by
  classical
  have hq (j : β) : conj (formaPolar Q w j) = ∑ l, conj (Q j l)*conj (coordenadaPolar w l) := by
    simp only [formaPolar,map_sum,map_mul]
  simp_rw [hq]
  unfold formaPolar
  rw [Fintype.prod_sum,Fintype.prod_sum,sum_mul]
  apply sum_congr rfl
  intro f _
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  simp only [prod_mul_distrib,mixtoPolar]
  rw [producto_por_multiplicidades f (coordenadaPolar w),
    producto_por_multiplicidades g (fun l => conj (coordenadaPolar w l))]
  simp only [map_pow]
  ring

theorem integrable_formas_polares (P : α→Fin K→ℂ) (Q : β→Fin K→ℂ) :
    Integrable (fun w => (∏ i, formaPolar P w i)*(∏ j, conj (formaPolar Q w j))) (leyPolar K) := by
  classical
  simp_rw [expansion_formas_polares]
  exact integrable_finset_sum _ (fun f _ => integrable_finset_sum _ (fun g _ =>
    (integrable_mixtoPolar (multiplicidadPolar f) (multiplicidadPolar g)).const_mul _))

theorem media_formas_emparejadas [DecidableEq α] [DecidableEq β] (P : α→Fin K→ℂ) (Q : β→Fin K→ℂ) :
    (∫ w, (∏ i, formaPolar P w i)*(∏ j, conj (formaPolar Q w j)) ∂leyPolar K) =
      ∑ f : α→Fin K, ∑ g : β→Fin K, ((∏ i, P i (f i))*(∏ j, conj (Q j (g j))))*
        (Fintype.card {e : α≃β // ∀i, g (e i)=f i} : ℂ) := by
  classical
  simp_rw [expansion_formas_polares]
  have hi (f : α→Fin K) (g : β→Fin K) := (integrable_mixtoPolar (multiplicidadPolar f) (multiplicidadPolar g)).const_mul
    ((∏ i, P i (f i))*(∏ j, conj (Q j (g j))))
  rw [integral_finset_sum _ (fun f _ => integrable_finset_sum _ (fun g _ => hi f g))]
  apply sum_congr rfl
  intro f _
  rw [integral_finset_sum _ (fun g _ => hi f g)]
  apply sum_congr rfl
  intro g _
  rw [integral_const_mul]
  have hm : (∫ w, mixtoPolar (multiplicidadPolar f) (multiplicidadPolar g) w ∂leyPolar K) = _ :=
    momento_mixto_polar (multiplicidadPolar f) (multiplicidadPolar g)
  rw [hm,numero_emparejamientos_polares]
  split_ifs <;> push_cast <;> rfl

end Erdos725.Articulo1
