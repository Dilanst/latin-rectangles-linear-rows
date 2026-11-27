import Erdos725Articulo1.Lineal
import Erdos725Articulo1.Bregman

namespace Erdos725.Articulo1

/-- Teorema 1.1 después de la fase 5a. -/
theorem lineal_sin_hip_bregman (hL : HipLestrella) (hC : HipCasillas) : TeoremaA ∧ TeoremaA_suelo :=
  lineal_condicional hL hC bregman

/-- Corolario 1.3 después de la fase 5a. -/
theorem hm_sin_hip_bregman (hL : HipLestrella) (hC : HipCasillas) :
    CorolarioHM_a ∧ CorolarioHM_b ∧ CorolarioHM_limite :=
  corolarios_de_lineal hL (lineal_sin_hip_bregman hL hC).1

end Erdos725.Articulo1
