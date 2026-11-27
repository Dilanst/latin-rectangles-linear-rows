import Erdos725Articulo1.F3Clase
import Erdos725Articulo1.EstaticaDeResto
import Erdos725Articulo1.Orden
import Erdos725Articulo1.Sublineal
import Erdos725Articulo1.ComparacionHM

namespace Erdos725.Articulo1

/-- Estimación estática de A.7 para toda la clase definida en el enunciado aceptado. -/
theorem lestrella : HipLestrella := by
  apply lestrella_de_resto_en_la_clase
  intro M γ hM hγ hg
  obtain ⟨K0,A,_,h⟩ := Diagramas.restoW_clase hM hγ hg
  refine ⟨K0,A,?_⟩
  intro K hK D hD hm hgap σ hdet hσ
  exact h K hK D hD hm hgap σ hdet (fun i => ⟨(hσ i).1,(hσ i).2.trans hgap⟩)

/-- Las dos afirmaciones del Teorema 1.2, incluida la forma relativa. -/
theorem teoremaS_final : TeoremaS ∧ TeoremaS_orden := by
  have h := sublineal_condicional lestrella
  exact ⟨h,teoremaS_imp_orden h⟩

theorem corolarioHM_b_final : CorolarioHM_b := by
  exact corolarioHM_b_de_teoremaS (sublineal_condicional lestrella)

end Erdos725.Articulo1
