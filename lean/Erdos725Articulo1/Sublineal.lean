import Erdos725Articulo1.UniformeCoef
import Erdos725Articulo1.ReduccionSublineal
import Erdos725Articulo1.ComparacionHM

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Teorema 1.2 con la estimación estática como único argumento. -/
theorem sublineal_condicional (hL : HipLestrella) : TeoremaS := by
  let c := (1/4 : ℝ)
  let r := (1/3 : ℝ)
  let g := c/(1-c)
  let D := CoefResidual.majC3 r g (g^2+2*g^3/(1-c))
  apply sublineal_de_coeficiente hL (abs_nonneg D)
  intro m n σ hσ _ hm4
  have hm : m < n := by omega
  have hfour : 4*(m:ℝ) ≤ n := by exact_mod_cast hm4
  have hmc : (m:ℝ) ≤ c*n := by dsimp [c]; linarith
  have hg : Razon m n ≤ r := by
    unfold Razon
    apply (div_le_iff₀ (sub_pos.mpr (show (m:ℝ)<n by exact_mod_cast hm))).mpr
    dsimp [r]
    linarith
  have hn := (norma_centrada_le_razon hσ hm).trans hg
  have hr : ‖Centrada σ‖ < 1 := lt_of_le_of_lt hn (by norm_num [r])
  have hC := CoefResidual.cota_uniforme_C3 hm (c:=c) (r:=r) (by norm_num [c]) hmc (by norm_num [r]) hn
  have hε : 0 ≤ CoefResidual.Eps (Centrada σ) :=
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)).trans (cotas_W_traza hσ hm hr).2.2.1
  exact (CoefResidual.cota_coeficiente hσ hm hr).trans
    (mul_le_mul_of_nonneg_right (hC.trans (le_abs_self D)) hε)

end Erdos725.Articulo1
