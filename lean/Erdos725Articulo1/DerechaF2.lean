import Erdos725Articulo1.MasaFormal
import Erdos725Articulo1.MomentosProducto
import Erdos725Articulo1.SumaWickFormal

open Finset Matrix PowerSeries

namespace Erdos725.Articulo1.Diagramas

/-- El miembro hW de (F2), en cada grado, coincide con el momento del producto
multiafín. La prueba usa únicamente identidades formales y sumas finitas. -/
theorem coef_derecha_F2 {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ)
    (L : Pol (Fin K ⊕ Fin K) →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila (bloque b) a P))
    (hfilas : ∀ i, ∑ j, b i j = 0) (hcolumnas : ∀ j, ∑ i, b i j = 0) (n : ℕ) :
    coeff n (prefactorFormal b * wickFormal b) = L (coeff (2*n) productoLineal) := by
  have hc (j : Fin K ⊕ Fin K) : ∑ i, bloque b i j = 0 := by
    cases j <;> simp [bloque,Fintype.sum_sum_type,hfilas,hcolumnas]
  rw [wickFormal,coef_producto_serie]
  calc
    _ = ∑ p ∈ range (n+1), coeff (n-p) (inclina L potencial (coeff (2*p) productoVertice)) := by
      apply sum_congr rfl
      intro p _
      have hp := momento_producto (bloque b) L h p
      rw [inclinada_bloque,masa_eq_prefactor b L h1 h] at hp
      rw [hp]
    _ = L (coeff (2*n) (productoVertice * doble (expFormal potencial))) :=
      suma_inclinada L potencial productoVertice n
    _ = _ := by rw [cancela_exponencial,borra_exp_lineal (bloque b) L h hc]

end Erdos725.Articulo1.Diagramas
