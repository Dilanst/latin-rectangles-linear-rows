import Erdos725Articulo1.EnsamblajeLineal
import Erdos725Articulo1.FilaLineal
import Erdos725Articulo1.LinealHM

namespace Erdos725.Articulo1

/-- El último dato que requiere la suma del Teorema 1.1 es el momento de 7.1. -/
theorem lineal_de_traza (hL : HipLestrella) (hB : HipBregman) (hV : MediaTrazaLineal) :
    TeoremaA ∧ TeoremaA_suelo := by
  apply teoremaA_de_fila
  intro c hc0 hc
  obtain ⟨N,C,_,h⟩ := fila_lineal_de_media_traza hL hB hV c hc0 hc
  exact ⟨N,C,h⟩

theorem corolarios_de_lineal (hL : HipLestrella) (hA : TeoremaA) :
    CorolarioHM_a ∧ CorolarioHM_b ∧ CorolarioHM_limite := by
  have ha := corolarioHM_a_de_teoremaA hA
  exact ⟨ha,corolarioHM_b_de_teoremaS (sublineal_condicional hL),corolarioHM_limite_de_a ha⟩

end Erdos725.Articulo1
