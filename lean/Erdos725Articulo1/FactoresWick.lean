import Erdos725Articulo1.SerieWick

open Matrix Finset PowerSeries

namespace Erdos725.Articulo1.Diagramas

variable {n : ℕ}

/-- Determinante de I+XB₀ en el anillo formal. -/
noncomputable def deltaFormal (b : Matrix (Fin n) (Fin n) ℝ) : PowerSeries ℝ :=
  (1 + sigmaFormal b).det

theorem delta_gram (b : Matrix (Fin n) (Fin n) ℝ) :
    deltaFormal b = (1 - (X : PowerSeries ℝ)^2 •
      ((b.map (C : ℝ →+* PowerSeries ℝ))ᵀ * b.map (C : ℝ →+* PowerSeries ℝ))).det :=
  det_bloque _ _

theorem constante_delta (b : Matrix (Fin n) (Fin n) ℝ) : constantCoeff (deltaFormal b) = 1 := by
  rw [deltaFormal,RingHom.map_det]
  have he : (1 + sigmaFormal b).map (constantCoeff : PowerSeries ℝ →+* ℝ) = 1 := by
    ext i j
    simp [Matrix.map_apply,Matrix.one_apply,sigmaFormal]
  rw [show constantCoeff.mapMatrix (1 + sigmaFormal b) = 1 from he,det_one]

private theorem admite_delta (b : Matrix (Fin n) (Fin n) ℝ) :
    HasSubst (deltaFormal b - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp [constante_delta])

/-- Raíz inversa del determinante con término constante uno. -/
noncomputable def prefactorFormal (b : Matrix (Fin n) (Fin n) ℝ) : PowerSeries ℝ :=
  (substAlgHom (admite_delta b) : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ)
    (binomialSeries ℝ (-1/2 : ℚ))

theorem prefactor_cuadrado (b : Matrix (Fin n) (Fin n) ℝ) :
    prefactorFormal b ^ 2 * deltaFormal b = 1 := by
  let e : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ := substAlgHom (admite_delta b)
  have h1 : e (binomialSeries ℝ (1 : ℚ)) = deltaFormal b := by
    have hb := binomialSeries_nat (R := ℚ) (A := ℝ) 1
    simp only [Nat.cast_one,pow_one] at hb
    rw [hb,map_add,map_one]
    change 1 + (substAlgHom (admite_delta b) (X : PowerSeries ℝ)) = _
    rw [substAlgHom_X]
    abel
  change e _ ^ 2 * deltaFormal b = 1
  rw [← h1,pow_two,← map_mul,← map_mul,← binomialSeries_add,← binomialSeries_add]
  norm_num

theorem constante_prefactor (b : Matrix (Fin n) (Fin n) ℝ) : constantCoeff (prefactorFormal b) = 1 := by
  have hz : constantCoeff (deltaFormal b - 1) = 0 := by simp [constante_delta]
  let B := PowerSeries.binomialSeries ℝ (-1/2 : ℚ)
  have hb : constantCoeff (B-1) = 0 := by simp [B]
  have hs := constantCoeff_subst_eq_zero hz (B-1) hb
  change constantCoeff ((subst (R := ℝ) (deltaFormal b - 1) (B-1)) : PowerSeries ℝ) = 0 at hs
  rw [← coe_substAlgHom (admite_delta b)] at hs
  rw [map_sub,map_one,map_sub,map_one,sub_eq_zero] at hs
  exact hs

/-- Serie de diagramas para las dos familias completas de índices del bloque XB₀. -/
noncomputable def wickFormal (b : Matrix (Fin n) (Fin n) ℝ) : PowerSeries ℝ :=
  serieDiagramas (univ : Finset (Fin n ⊕ Fin n)).toList (nucleoFormal b)

/-- Polinomio de menores con coeficientes reales constantes en ℝ⟦X⟧. -/
noncomputable def menoresFormal (b : Matrix (Fin n) (Fin n) ℝ) : PowerSeries ℝ :=
  ∑ I : Finset (Fin n), X ^ I.card * C (sumaMenores b I)

theorem menoresFormal_eq_wickBipartito (b : Matrix (Fin n) (Fin n) ℝ) :
    menoresFormal b = ∑ I : Finset (Fin n), ∑ V : Finset (Fin n), ∑ p : Pareo (↥I ⊕ ↥V),
      pesoBipartito (fun (v : ↥V) (i : ↥I) => X * C (b v.val i.val)) p :=
  (wickMultiafin_escalar C b X).symm

private theorem terminos_cero {ι : Type*} [Fintype ι] (l : List ι) (D : ι → ι → PowerSeries ℝ) :
    terminosPares l D 0 = 1 := by
  classical
  have he : l.flatMap (fun _ => ([] : List ι)) = [] := by induction l <;> simp_all
  simp [terminosPares,Fin.fin_one_eq_zero,primeros_phi.1,he,wick]

theorem constante_wickFormal (b : Matrix (Fin n) (Fin n) ℝ) : constantCoeff (wickFormal b) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [wickFormal,serieDiagramas,terminos_cero]

theorem constante_menoresFormal (b : Matrix (Fin n) (Fin n) ℝ) :
    constantCoeff (menoresFormal b) = 1 := by
  classical
  rw [menoresFormal,map_sum,sum_eq_single (∅ : Finset (Fin n))]
  · simp [sumaMenores,Fintype.card_perm,Nat.factorial_ne_zero]
  · intro I _ hi
    simp [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hi))]
  · simp

theorem F2_orden_cero (b : Matrix (Fin n) (Fin n) ℝ) :
    coeff 0 (menoresFormal b) = coeff 0 (prefactorFormal b * wickFormal b) := by
  simp [coeff_zero_eq_constantCoeff, constante_prefactor,constante_wickFormal,constante_menoresFormal]

end Erdos725.Articulo1.Diagramas
