import Erdos725Articulo1.Lineal

namespace Erdos725.Articulo1

/-! ## 5. Objetivos de las fases 3 y 4 -/

/-- Fase 3: el Teorema 1.2 a partir de (L*). -/
theorem teoremaS_de_Lestrella (hL : HipLestrella) : TeoremaS := by
  exact sublineal_condicional hL

/-- Fase 3: el Corolario 1.3(b) a partir de (L*). -/
theorem corolarioHM_b_de_Lestrella (hL : HipLestrella) : CorolarioHM_b := by
  exact corolarioHM_b_de_teoremaS (sublineal_condicional hL)

/-- Fase 4: el Teorema 1.1 a partir de las tres hipótesis. -/
theorem teoremaA_de_hipotesis (hL : HipLestrella) (hC : HipCasillas) (hB : HipBregman) :
    TeoremaA ∧ TeoremaA_suelo := by
  exact lineal_condicional hL hC hB

/-- Fase 4: el Corolario 1.3 completo. -/
theorem corolarioHM_de_hipotesis (hL : HipLestrella) (hC : HipCasillas) (hB : HipBregman) :
    CorolarioHM_a ∧ CorolarioHM_b ∧ CorolarioHM_limite := by
  exact corolarios_de_lineal hL (lineal_condicional hL hC hB).1

end Erdos725.Articulo1
