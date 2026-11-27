import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1.Diagramas

/-- La media aritmética acota el producto cuando se conoce su valor positivo. -/
private theorem producto_de_media {n : ℕ} (u : Fin n → ℝ) {s : ℝ} (hs : 0<s)
    (hu : ∀ i, 0≤u i) (h : ∑ i, u i=n*s) : ∏ i, u i ≤ s^n := by
  have h1 (i : Fin n) : u i ≤ s*Real.exp (u i/s-1) := by
    have he := Real.add_one_le_exp (u i/s-1)
    rw [mul_comm s]
    apply (div_le_iff₀ hs).mp
    linarith
  calc
    _ ≤ ∏ i, (s*Real.exp (u i/s-1)) := prod_le_prod (fun i _ => hu i) (fun i _ => h1 i)
    _ = s^n := by
      rw [prod_mul_distrib,← Real.exp_sum]
      simp [sum_sub_distrib,← sum_div,h,ne_of_gt hs]

/-- La suma cero de las coordenadas elimina el término lineal de la media cuadrática. -/
theorem producto_centrado {n : ℕ} (hn : 0<n) (z : Fin n → ℂ) (hz : ∑ i, z i=0) :
    (∏ i, ‖1+z i‖^2) ≤ (1+(∑ i, ‖z i‖^2)/(n:ℝ))^n := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hR : ∑ i, (z i).re=0 := by
    simpa using congrArg Complex.re hz
  have hq (i : Fin n) : ‖1+z i‖^2=1+2*(z i).re+‖z i‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply]; ring
  apply producto_de_media _ (by positivity) (fun i => sq_nonneg _)
  simp_rw [hq]
  simp [sum_add_distrib,← mul_sum,hR,mul_add]
  field_simp

/-- Cota exponencial del producto de factores de la transformada, en la ventana de A.3. -/
theorem producto_espectral {ι : Type*} [Fintype ι] (u : ι → ℝ) {θ : ℝ} (hθ : θ<1)
    (hu : ∀ i, 0≤u i) (h : ∀ i, u i ≤ θ) :
    ∏ i, (1-u i)⁻¹ ≤ Real.exp ((∑ i, u i)/(1-θ)) := by
  have h0 (i : ι) : 0<1-u i := by linarith [h i]
  have hh (i : ι) : (1-u i)⁻¹ ≤ Real.exp (u i/(1-θ)) := by
    rw [← Real.exp_log (inv_pos.mpr (h0 i)),Real.exp_le_exp]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (h0 i))
    calc
      _ ≤ (1-u i)⁻¹-1 := hl
      _ = u i/(1-u i) := by field_simp [ne_of_gt (h0 i)]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (hu i) (by linarith) (by linarith [h i])
  rw [sum_div,Real.exp_sum]
  exact prod_le_prod (fun i _ => (inv_pos.mpr (h0 i)).le) (fun i _ => hh i)

end Erdos725.Articulo1.Diagramas
