import Erdos725Articulo1.RestoExceso
import Erdos725Articulo1.ValorPropagador
import Erdos725Articulo1.AnaliticaCoef

open Finset Matrix PowerSeries
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

noncomputable def lambdaF3 (M γ : ℝ) := 192*(12*M/γ)^2*(7*Real.sqrt M/γ)^2

noncomputable def constanteF3 (M γ : ℝ) :=
  5*(12*M/γ)^3/3+2*(lambdaF3 M γ)^2+28*(lambdaF3 M γ)^3

noncomputable def covFisica {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) :=
  let P := s • Propagador.simetrico D
  P*(1+P)⁻¹

theorem base_exceso_fisico {K : ℕ} (hK : 0<K) (D : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) :
    baseExceso (covFisica D s) = (coefFisico D s).re/K := by
  have hn : (K:ℝ)≠0 := by exact_mod_cast hK.ne'
  rw [coefFisico_real,Complex.ofReal_re,mul_div_cancel_left₀ _ hn]
  unfold baseExceso
  dsimp only [covFisica]
  rw [mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a _
    ring
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro t _
    ring

theorem Evalua.cota {r A x : ℝ} {f : PowerSeries ℝ}
    (hf : Evalua f x) (h : Mayorada r f A) (hr : 1≤r) : |x|≤A := by
  rw [← hf.2.tsum_eq]
  have hn : Summable (fun n => ‖coeff n f‖) := hf.1
  apply (norm_tsum_le_tsum_norm hn).trans
  exact (hf.1.tsum_le_tsum (fun n => le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr)) h.1).trans h.2

end Erdos725.Articulo1.Diagramas
