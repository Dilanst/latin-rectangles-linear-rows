import Erdos725Articulo1.NormaSchurTorre

open Finset Matrix
namespace Erdos725.Articulo1

/-- Primer término de log det(I−P⁺W) expresado mediante los pesos retirados,
los pesos desplazados y el Green físico evaluado antes del borrado. -/
theorem primer_orden_schur_torre {n : ℕ} (hn : 0<n)
    (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit (bloqueMarcado D r c).det) (hG : IsUnit (hessianoAjustado D).det) :
    let i := indiceRetenido r c
    let G := (hessianoAjustado D)⁻¹
    let V := G.submatrix i i
    let W := complementoSchur D r c-operadorIncidencia Y
    (inversaSchur D r c*W).trace =
      (∑ a, pesoRetirado D r c a*V a a)+
      (∑ a, ∑ b, (D (r.succAbove a) (c.succAbove b)-Y a b)*valorIncidencia V a b)-
      (2/((n:ℝ)+1)-2+(∑ j, D r j)*G (.inl r) (.inl r)+(∑ j, D j c)*G (.inr c) (.inr c)+
        2*D r c*G (.inl r) (.inr c)) := by
  let R := D.submatrix r.succAbove c.succAbove
  let F := correccionSchur D r c
  let V := ((hessianoAjustado D)⁻¹).submatrix (indiceRetenido r c) (indiceRetenido r c)
  let d := pesoRetirado D r c
  have he : operadorIncidencia R-operadorIncidencia Y=cambioHessiano (R-Y) := by
    have h := cambio_hessiano_resta Y R
    change (operadorIncidencia R+mediaSignada n)-(operadorIncidencia Y+mediaSignada n)=_ at h
    simpa only [add_sub_add_right_eq_sub] using h
  have hW : complementoSchur D r c-operadorIncidencia Y=diagonal d+cambioHessiano (R-Y)-F := by
    rw [formula_complemento_schur,← he]
    change operadorIncidencia R+diagonal d-F-operadorIncidencia Y=_
    abel
  have hdiag : (V*diagonal d).trace=∑ a, d a*V a a := by
    simp [Matrix.trace,mul_diagonal,mul_comm]
  dsimp only
  rw [traza_green_schur hn D r c hA hG Y,hW,mul_sub,mul_add,trace_sub,trace_add]
  change (V*diagonal d).trace+(V*cambioHessiano (R-Y)).trace-(V*F).trace=_
  rw [hdiag,traza_lineal_hessiano,show (V*F).trace=_ from traza_schur_torre D r c hA hG]
  rfl

end Erdos725.Articulo1

