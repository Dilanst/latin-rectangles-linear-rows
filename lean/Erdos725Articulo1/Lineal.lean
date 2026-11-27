import Erdos725Articulo1.LinealDeTraza
import Erdos725Articulo1.VarianzaCodigo

namespace Erdos725.Articulo1

/-- Proposición 7.1, estimación de la traza con la ley sobre Lat m n. -/
theorem traza_lineal_condicional (hC : HipCasillas) : MediaTrazaLineal :=
  media_traza_de_varianza (fun _ hc0 hc => varianza_codigo_lineal hC hc0 hc)

/-- Teorema 1.1 en el rango lineal, bajo las tres hipótesis aprobadas. -/
theorem lineal_condicional (hL : HipLestrella) (hC : HipCasillas) (hB : HipBregman) :
    TeoremaA ∧ TeoremaA_suelo :=
  lineal_de_traza hL hB (traza_lineal_condicional hC)

end Erdos725.Articulo1
