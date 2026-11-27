import Erdos725Articulo1.CancelacionLineal
import Erdos725Articulo1.SerieWick

open Finset PowerSeries

namespace Erdos725.Articulo1.Diagramas

private theorem suma_pares {G : Type*} [AddCommMonoid G] (f : ℕ → G) (n : ℕ) :
    (∑ k ∈ range (2*n+1), if 2 ∣ k then f k else 0) = ∑ j ∈ range (n+1), f (2*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    rw [sum_range_succ (fun j => f (2*j)) (n+1)]
    have hodd : ¬ 2 ∣ 2*n+1 := by omega
    have heven : 2 ∣ 2*n+1+1 := by omega
    simp [hodd,heven,Nat.mul_succ]

private theorem coef_doble_prod {R : Type*} [CommRing R] (g f : PowerSeries R) (n : ℕ) :
    coeff (2*n) (doble g * f) =
      ∑ p ∈ range (n+1), coeff (n-p) g * coeff (2*p) f := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [doble,coeff_expand,ite_mul,zero_mul]
  rw [suma_pares]
  let v (k : ℕ) := coeff k g * coeff (2*(n-k)) f
  calc
    _ = ∑ j ∈ range (n+1), v j := by
      apply sum_congr rfl
      intro j _
      simp [v,Nat.mul_sub]
    _ = ∑ j ∈ range (n+1), v ((n+1)-1-j) := (sum_range_reflect v (n+1)).symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp [v,show n-(n-j) = j by omega]

/-- Coeficiente de la convolución del peso cuadrático con una serie de polinomios. -/
theorem suma_inclinada {ι : Type*} (L : Pol ι →ₗ[ℝ] ℝ) (V : Pol ι) (f : PowerSeries (Pol ι)) (n : ℕ) :
    (∑ p ∈ range (n+1), coeff (n-p) (inclina L V (coeff (2*p) f))) =
      L (coeff (2*n) (f * doble (expFormal V))) := by
  rw [mul_comm f,coef_doble_prod,map_sum]
  apply sum_congr rfl
  intro p _
  let k := n-p
  change coeff k (inclina L V (coeff (2*p) f)) = L (coeff k (expFormal V) * _)
  rw [coef_inclina,expFormal,coeff_rescale,coeff_exp]
  have he : (algebraMap ℚ (Pol ι)) (1 / k.factorial) =
      MvPolynomial.C ((k.factorial : ℝ)⁻¹) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℝ (Pol ι)]
    norm_num
  rw [he,show (V^k * MvPolynomial.C ((k.factorial:ℝ)⁻¹)) * coeff (2*p) f =
    MvPolynomial.C ((k.factorial:ℝ)⁻¹) * (coeff (2*p) f * V^k) by ring,
    ← MvPolynomial.smul_eq_C_mul,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- El prefactor puede introducirse en la suma finita de clases antes de extraer el coeficiente. -/
theorem coef_producto_serie {ι : Type*} [Fintype ι] (l : List ι) (D : ι → ι → Serie)
    (H : Serie) (n : ℕ) : coeff n (H * serieDiagramas l D) =
      ∑ p ∈ range (n+1), coeff (n-p) (H * terminosPares l D p) := by
  let F := ∑ p ∈ range (n+1), terminosPares l (fun a b => X * D a b) p
  have he : coeff n (H * serieDiagramas l D) = coeff n (H * F) := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro ij hij
    have hij' := mem_antidiagonal.mp hij
    rw [coef_serieDiagramas l D (show ij.2 ≤ n by omega)]
  rw [he]
  dsimp only [F]
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro p hp
  have hp' := mem_range.mp hp
  rw [terminos_homogeneos,show H*(X^p*terminosPares l D p) = X^p*(H*terminosPares l D p) by ring,
    coeff_X_pow_mul',if_pos (by omega)]

end Erdos725.Articulo1.Diagramas
