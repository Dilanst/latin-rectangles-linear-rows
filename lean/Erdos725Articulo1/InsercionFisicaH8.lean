import Erdos725Articulo1.ComposicionFisicaH8
import Erdos725Articulo1.InsercionFisicaH7

namespace Erdos725.Articulo1

/-- Estimación uniforme del predictor físico para dos casillas en líneas distintas. -/
theorem insercion_fisica_H8 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    InsercionDobleUniforme C γ :=
  composicion_fisica_H8 hC hg (insercion_fisica_H7 hC hg)
    (insercion_fisica_H7 (by positivity) (by positivity))

end Erdos725.Articulo1
