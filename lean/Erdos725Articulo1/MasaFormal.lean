import Erdos725Articulo1.InclinacionWick
import Erdos725Articulo1.JacobiFormal
import Erdos725Articulo1.FactoresWick

open Matrix Finset PowerSeries

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem constante_de_derivada (Q : Serie) (hd : derivative ℝ Q = 0)
    (hc : constantCoeff Q = 1) : Q = 1 := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have hs := congrArg (coeff n) hd
    rw [coeff_derivative,map_zero] at hs
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    simp [(mul_eq_zero.mp hs).resolve_right hn]

theorem masa_al_cuadrado (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) :
    let H := inclina L potencial 1
    H^2 * (1+(X : Serie) • constanteMat A).det = 1 := by
  let H := inclina L potencial 1
  let M := 1+(X : Serie) • constanteMat A
  let T := (matrizInclinada A).trace
  have hh : 2 * derivative ℝ H = -H * T := ecuacion_masa A L h
  have hj : derivative ℝ M.det = M.det*T := by
    rw [show T = (constanteMat A * M⁻¹).trace from congrArg Matrix.trace (inclinada_conmuta A)]
    exact jacobi_formal A
  change H^2 * M.det = 1
  apply constante_de_derivada
  · rw [pow_two,Derivation.leibniz,Derivation.leibniz,hj]
    simp only [smul_eq_mul]
    linear_combination H*M.det*hh
  · have hc : constantCoeff H = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [H,coef_inclina,h1]
    have hm : (constantCoeff : Serie →+* ℝ).mapMatrix M = 1 := by
      ext i j; simp [M,Matrix.one_apply]
    rw [map_mul,map_pow,hc,one_pow,one_mul,RingHom.map_det,hm,det_one]

theorem constanteMat_bloque {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    constanteMat (bloque b) = bloque (b.map (C : ℝ →+* Serie)) := by
  ext i j
  cases i <;> cases j <;> simp [constanteMat,bloque]

theorem inclinada_bloque {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    matrizInclinada (bloque b) = nucleoFormal b := by
  rw [inclinada_conmuta,constanteMat_bloque]
  rfl

/-- La masa del funcional inclinado coincide con la raíz formal del determinante de (F2). -/
theorem masa_eq_prefactor {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ)
    (L : Pol (Fin n ⊕ Fin n) →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila (bloque b) a P)) :
    inclina L potencial 1 = prefactorFormal b := by
  let H := inclina L potencial 1
  have he := masa_al_cuadrado (bloque b) L h1 h
  dsimp only at he
  rw [constanteMat_bloque] at he
  have hh : H^2 * deltaFormal b = (prefactorFormal b)^2 * deltaFormal b :=
    he.trans (prefactor_cuadrado b).symm
  have hδ : deltaFormal b ≠ 0 := (unidad_formal b).ne_zero
  obtain hp | hn := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hδ hh)
  · exact hp
  · have hc : constantCoeff H = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [H,coef_inclina,h1]
    have hh' := congrArg constantCoeff hn
    rw [hc,map_neg,constante_prefactor] at hh'
    norm_num at hh'

end Erdos725.Articulo1.Diagramas
