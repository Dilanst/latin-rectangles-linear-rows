import Erdos725Articulo1.WickExcesoUno

open MvPolynomial

namespace Erdos725.Articulo1.Diagramas

variable {ι R : Type*} [CommRing R]

noncomputable def monomioLista (l : List ι) : MvPolynomial ι R := (l.map X).prod

/-- Derivación en la dirección de la fila a de la covarianza. -/
noncomputable def derivaFila (A : ι → ι → R) (a : ι) :
    Derivation R (MvPolynomial ι R) (MvPolynomial ι R) :=
  mkDerivation R (fun b => C (A a b))

theorem deriva_monomio (A : ι → ι → R) (a : ι) (l : List ι) :
    derivaFila A a (monomioLista l) =
      ((eligeOcurrencia l).map (fun y => C (A a y.1) * monomioLista y.2)).sum := by
  induction l with
  | nil => simp [monomioLista,eligeOcurrencia]
  | cons b l ih =>
    change derivaFila A a (X b * monomioLista l) = _
    simp only [Derivation.leibniz, smul_eq_mul,ih,eligeOcurrencia,List.map_cons,List.map_map,
      List.sum_cons]
    rw [show derivaFila A a (X b) = C (A a b) from mkDerivation_X _ _ _,← List.sum_map_mul_left]
    rw [add_comm, mul_comm (monomioLista l)]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    simp [monomioLista, mul_left_comm]

theorem longitud_quita {l : List ι} {y : ι × List ι} (hy : y ∈ eligeOcurrencia l) :
    y.2.length+1 = l.length := by
  induction l generalizing y with
  | nil => simp [eligeOcurrencia] at hy
  | cons a l ih =>
    simp only [eligeOcurrencia,List.mem_cons,List.mem_map] at hy
    rcases hy with rfl | ⟨y,hy,rfl⟩
    · rfl
    · have hh := ih hy
      simp only [List.length_cons]
      omega

private theorem formula_stein (A : ι → ι → R) (L : MvPolynomial ι R →ₗ[R] R)
    (h : ∀ a q, L (X a * q) = L (derivaFila A a q)) (a : ι) (l : List ι) :
    L (monomioLista (a::l)) =
      ((eligeOcurrencia l).map (fun y => A a y.1 * L (monomioLista y.2))).sum := by
  change L (X a * monomioLista l) = _
  rw [h,deriva_monomio, map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  change L (C (A a y.1) * _) = _
  rw [← smul_eq_C_mul, map_smul,smul_eq_mul]

/-- Regla de Isserlis en todos los grados pares, a partir de la identidad de integración
por partes de Stein para polinomios. El término de grado cero fija la normalización. -/
theorem isserlis_par (A : ι → ι → R) (L : MvPolynomial ι R →ₗ[R] R) (h1 : L 1 = 1)
    (h : ∀ a q, L (X a * q) = L (derivaFila A a q))
    (p : ℕ) (l : List ι) (hl : l.length = 2*p) : L (monomioLista l) = wick A p l := by
  induction p generalizing l with
  | zero =>
    have he : l = [] := by simpa using hl
    simp [he,monomioLista,wick,h1]
  | succ p ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [formula_stein A L h,wick]
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      have hh := longitud_quita hy
      rw [ih y.2 (by simp only [List.length_cons] at hl; omega)]

/-- Todos los momentos de grado impar se anulan bajo la misma identidad de Stein. -/
theorem isserlis_impar (A : ι → ι → R) (L : MvPolynomial ι R →ₗ[R] R)
    (h : ∀ a q, L (X a * q) = L (derivaFila A a q))
    (p : ℕ) (l : List ι) (hl : l.length = 2*p+1) : L (monomioLista l) = 0 := by
  induction p generalizing l with
  | zero =>
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    rw [ha, formula_stein A L h]
    rfl
  | succ p ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [formula_stein A L h]
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      have hh := longitud_quita hy
      rw [ih y.2 (by simp only [List.length_cons] at hl; omega), mul_zero]

end Erdos725.Articulo1.Diagramas
