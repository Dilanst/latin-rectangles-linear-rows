import Erdos725Articulo1.CuentaExceso
import Erdos725Articulo1.SeriePropagador

open Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

/-- Suma de índices de un emparejamiento arbitrario, incluso si contiene lazos. -/
theorem etiquetas_emparejamiento {ι : Type*} [Fintype ι] {K v j : ℕ}
    (hK : 0<K) (hc : Fintype.card ι=2*K) (hv : v≤2*j) {a b : ℝ}
    (ha : 1≤a) (hab : 2*a≤b^2) (w : ι → ι → ℝ) (hw : ∀ i i', 0≤w i i')
    (hm : ∀ i i', w i i' ≤ a/K) (e : Fin (v+j) → Fin v × Fin v) :
    (∑ f : Fin v → ι, ∏ i, w (f (e i).1) (f (e i).2)) ≤ (2*a^2*b^2/K)^j := by
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  have h0 : 0≤a := by linarith
  have h2 : 1≤2*a := by linarith
  have hu : ∀ f : Fin v → ι, (∏ i, w (f (e i).1) (f (e i).2)) ≤ (a/K)^(v+j) := by
    intro f
    simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s:=univ) (fun (i : Fin (v+j)) _ => hw (f (e i).1) (f (e i).2))
      (fun i _ => hm (f (e i).1) (f (e i).2))
  calc
    _ ≤ ∑ _f : Fin v → ι, (a/K)^(v+j) := sum_le_sum fun f _ => hu f
    _ = (2*(K:ℝ))^v * (a/K)^(v+j) := by simp [hc]
    _ = (2*a)^v*a^j / K^j := by simp only [pow_add,div_pow,mul_pow]; field_simp
    _ ≤ (2*a)^(2*j)*a^j / K^j := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2 hv) (pow_nonneg h0 _)) (pow_nonneg hk.le _)
    _ = ((4*a^3)/K)^j := by rw [pow_mul,← mul_pow,← div_pow]; congr 2; ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ hk.le
      nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hab)]

/-- Las constantes del propagador permiten la cuenta directa con la constante de A.2. -/
theorem constantes_etiquetas {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (h1 : γ≤1) :
    1≤12*M/γ ∧ 2*(12*M/γ)≤(7*Real.sqrt M/γ)^2 := by
  have hp : 0≤M := by linarith
  constructor
  · apply (le_div_iff₀ hγ).mpr; linarith
  · rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
    have hr := Real.sq_sqrt hp
    field_simp
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h1)]

end Erdos725.Articulo1.Diagramas
