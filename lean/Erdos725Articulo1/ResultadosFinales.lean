import Erdos725Articulo1.Lestrella
import Erdos725Articulo1.ResultadosDeEstatica

namespace Erdos725.Articulo1

/-- Lema 6.1 sobre la ley uniforme de los emparejamientos de la máscara. -/
theorem casillas : HipCasillas := hipCasillas_de_hipLestrella lestrella

/-- Teorema 1.1 y su versión con parte entera. -/
theorem teoremaA_final : TeoremaA ∧ TeoremaA_suelo := teoremaA_de_estatica lestrella

/-- Las dos estimaciones de 1.3 y el límite de la razón de los recuentos. -/
theorem corolarioHM_final : CorolarioHM_a ∧ CorolarioHM_b ∧ CorolarioHM_limite :=
  corolarioHM_de_estatica lestrella

end Erdos725.Articulo1
