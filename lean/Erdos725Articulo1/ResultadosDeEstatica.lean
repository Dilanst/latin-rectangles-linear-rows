import Erdos725Articulo1.CasillasDeEstatica
import Erdos725Articulo1.SinHipBregman
import Erdos725Articulo1.Orden

namespace Erdos725.Articulo1

/-- Teorema 1.1 con su consecuencia para la parte entera [intro.tex:44–55]. -/
theorem teoremaA_de_estatica (hL : HipLestrella) : TeoremaA ∧ TeoremaA_suelo :=
  lineal_sin_hip_bregman hL (hipCasillas_de_hipLestrella hL)

/-- Teorema 1.2 con la cota de orden de la línea 65 [intro.tex:57–66]. -/
theorem teoremaS_de_estatica (hL : HipLestrella) : TeoremaS ∧ TeoremaS_orden := by
  have hS := sublineal_condicional hL
  exact ⟨hS,teoremaS_imp_orden hS⟩

/-- Corolario 1.3, incluidas las dos estimaciones y el límite [intro.tex:79–87]. -/
theorem corolarioHM_de_estatica (hL : HipLestrella) :
    CorolarioHM_a ∧ CorolarioHM_b ∧ CorolarioHM_limite :=
  corolarios_de_lineal hL (teoremaA_de_estatica hL).1

end Erdos725.Articulo1

