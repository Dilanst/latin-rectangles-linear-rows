import Erdos725Articulo1.Momentos
import Erdos725Articulo1.Fibras

open Finset

namespace Erdos725.Articulo1

/-- Identidad de energía de un par finito con regresión exacta [li.tex:56-61]. -/
theorem energia_regresion {S : Type*} [Fintype S] (r : RegresionLi S) :
    (∑ x, ∑ y, r.p x y * (r.Z x - r.Z y)^2) =
      (2 * r.tasa) * ∑ x, r.datos.marginal x * (r.Z x-r.centro)^2 := by
  have h := r.datos.simetrizacion (fun x => r.Z x-r.centro)
  change (∑ x, r.datos.marginal x * (r.Z x-r.centro) * (r.Z x-r.centro)) =
    (∑ x, ∑ y, r.p x y * ((r.Z x-r.Z y)/r.tasa) * ((r.Z x-r.centro)-(r.Z y-r.centro))) / 2 at h
  have inner (x y : S) : r.p x y * ((r.Z x-r.Z y)/r.tasa) * ((r.Z x-r.centro)-(r.Z y-r.centro))
      = (r.p x y * (r.Z x-r.Z y)^2) / r.tasa := by ring
  simp_rw [inner] at h
  simp only [← sum_div, mul_assoc, ← sq] at h
  field_simp [ne_of_gt r.tasa_pos] at h
  linarith

/-- La media uniforme como suma sobre el subtipo de rectángulos. -/
theorem media_subtipo {m n : ℕ} (f : (Fin m → Equiv.Perm (Fin n)) → ℝ) :
    mediaLat m n f = (∑ R : ↥(Lat m n), f R.val) / L m n := by
  unfold mediaLat
  rw [Finset.sum_coe_sort]

end Erdos725.Articulo1
