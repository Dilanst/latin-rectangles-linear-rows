import Erdos725Articulo1.WickDerivacion

open Finset Matrix

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*}

abbrev Pol (ι : Type*) := MvPolynomial ι ℝ
abbrev Serie := PowerSeries ℝ

/-- Inclinación formal L(P exp(XV)), definida coeficiente por coeficiente para cualquier
forma lineal L en los polinomios de las variables gaussianas. -/
noncomputable def inclina (L : Pol ι →ₗ[ℝ] ℝ) (V : Pol ι) : Pol ι →ₗ[ℝ] Serie where
  toFun P := PowerSeries.mk (fun k => L (P * V^k) / k.factorial)
  map_add' P Q := by ext k; simp [add_mul,add_div]
  map_smul' r P := by ext k; simp [mul_div_assoc]

theorem coef_inclina (L : Pol ι →ₗ[ℝ] ℝ) (V P : Pol ι) (k : ℕ) :
    PowerSeries.coeff k (inclina L V P) = L (P * V^k) / k.factorial := by
  exact PowerSeries.coeff_mk k (fun j => L (P * V^j) / j.factorial)

theorem stein_inclina (A : ι → ι → ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) (V P : Pol ι) (a : ι) :
    inclina L V (MvPolynomial.X a * P) = inclina L V (derivaFila A a P) +
      PowerSeries.X * inclina L V (derivaFila A a V * P) := by
  have hk (k : ℕ) : L ((MvPolynomial.X a * P) * V^k) =
      L (derivaFila A a P * V^k) + k * L ((derivaFila A a V * P) * V^(k-1)) := by
    rw [mul_assoc,h,Derivation.leibniz,Derivation.leibniz_pow]
    simp only [smul_eq_mul]
    rw [show P * (k • (V^(k-1)*derivaFila A a V)) = k • ((derivaFila A a V * P) * V^(k-1))
      by simp only [nsmul_eq_mul]; ring, map_add,map_nsmul,nsmul_eq_mul]
    rw [mul_comm (V^k)]
    ring
  ext k
  cases k with
  | zero =>
    rw [map_add,coef_inclina,coef_inclina,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [h]
  | succ k =>
    have hx (s : Serie) : PowerSeries.coeff (k+1) (PowerSeries.X*s) = PowerSeries.coeff k s := by
      simp
    rw [map_add,hx,coef_inclina,coef_inclina,coef_inclina,hk,
      Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul]
    have hn : (k+1 : ℝ) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp

variable [Fintype ι] [DecidableEq ι]

/-- El término cuadrático que transforma A en A(I+XA)⁻¹. -/
noncomputable def potencial : Pol ι := (-1/2 : ℝ) • ∑ j : ι, (MvPolynomial.X j)^2

omit [DecidableEq ι] in
theorem deriva_potencial (A : ι → ι → ℝ) (a : ι) :
    derivaFila A a (potencial (ι:=ι)) = - ∑ j, A a j • MvPolynomial.X j := by
  classical
  have hs (r : ℝ) (P : Pol ι) : derivaFila A a (r • P) = r • derivaFila A a P :=
    (derivaFila A a).toLinearMap.map_smul r P
  rw [potencial,hs,map_sum,Finset.smul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [Derivation.leibniz_pow,show derivaFila A a (MvPolynomial.X j) = MvPolynomial.C (A a j)
    from MvPolynomial.mkDerivation_X _ _ _]
  have hm : (MvPolynomial.C (-1/2 : ℝ) : Pol ι) * 2 = -1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
    norm_num
  simp only [Nat.reduceSub,pow_one,smul_eq_mul,nsmul_eq_mul,MvPolynomial.smul_eq_C_mul]
  linear_combination (MvPolynomial.X j * MvPolynomial.C (A a j)) * hm

/-- Matriz con los coeficientes reales de A vistos como series constantes. -/
noncomputable def constanteMat (A : Matrix ι ι ℝ) : Matrix ι ι Serie :=
  A.map (PowerSeries.C : ℝ →+* Serie)

theorem det_invertible_serie (A : Matrix ι ι ℝ) :
    IsUnit (1+(PowerSeries.X : Serie) • constanteMat A).det := by
  refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
  rw [RingHom.map_det]
  have he : (1+(PowerSeries.X : Serie) • constanteMat A).map
      (PowerSeries.constantCoeff : Serie →+* ℝ) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [show PowerSeries.constantCoeff.mapMatrix _ = _ from he,det_one]
  exact isUnit_one

omit [DecidableEq ι] in
theorem ecuacion_momentos (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) (P : Pol ι) :
    let M := inclina L (potencial (ι:=ι))
    ∀ a, M (MvPolynomial.X a * P) + PowerSeries.X *
      (∑ j, PowerSeries.C (A a j) * M (MvPolynomial.X j * P)) = M (derivaFila A a P) := by
  dsimp only
  intro a
  have hs := stein_inclina A L h potencial P a
  rw [deriva_potencial,neg_mul,Finset.sum_mul,map_neg,map_sum] at hs
  have he (j : ι) : inclina L potencial ((A a j • MvPolynomial.X j)*P) =
      PowerSeries.C (A a j) * inclina L potencial (MvPolynomial.X j * P) := by
    rw [smul_mul_assoc,map_smul,PowerSeries.smul_eq_C_mul]
  simp_rw [he] at hs
  rw [hs]
  ring

/-- La inversión de I+XA resuelve la relación de momentos a todos los órdenes. -/
theorem momentos_resueltos (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) (P : Pol ι) :
    let M := inclina L (potencial (ι:=ι))
    (fun a => M (MvPolynomial.X a * P)) = (1 + (PowerSeries.X : Serie) • constanteMat A)⁻¹ *ᵥ
      (fun a => M (derivaFila A a P)) := by
  dsimp only
  let v (a : ι) := inclina L potencial (MvPolynomial.X a * P)
  let D := 1 + (PowerSeries.X : Serie) • constanteMat A
  have he : D *ᵥ v = (fun a => inclina L potencial (derivaFila A a P)) := by
    change (1 + (PowerSeries.X : Serie) • constanteMat A) *ᵥ v = _
    rw [Matrix.add_mulVec,one_mulVec,Matrix.smul_mulVec]
    funext a
    exact ecuacion_momentos A L h P a
  change v = D⁻¹ *ᵥ _
  rw [← he,mulVec_mulVec,nonsing_inv_mul _ (det_invertible_serie A),one_mulVec]

noncomputable def matrizInclinada (A : Matrix ι ι ℝ) : Matrix ι ι Serie :=
  (1+(PowerSeries.X : Serie) • constanteMat A)⁻¹ * constanteMat A

theorem inclinada_conmuta (A : Matrix ι ι ℝ) :
    matrizInclinada A = constanteMat A * (1+(PowerSeries.X : Serie) • constanteMat A)⁻¹ := by
  let B := constanteMat A
  let T := 1 + (PowerSeries.X : Serie) • B
  have hu : IsUnit T.det := det_invertible_serie A
  have hc : T * B = B*T := by simp [T,add_mul,mul_add]
  change T⁻¹ * B = B * T⁻¹
  calc
    _ = T⁻¹ * ((B*T)*T⁻¹) := by rw [Matrix.mul_assoc,mul_nonsing_inv _ hu,Matrix.mul_one]
    _ = _ := by rw [← hc,← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ hu,one_mul]

omit [DecidableEq ι] in
private theorem suma_pesos {γ : Type*} (E : Matrix ι ι Serie) (B : Matrix ι ι ℝ) (a : ι)
    (j : γ → ι) (w : γ → Serie) (l : List γ) :
    (∑ i, E a i * (l.map (fun y => PowerSeries.C (B i (j y)) * w y)).sum) =
      (l.map (fun y => (E * constanteMat B) a (j y) * w y)).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]
    congr 1
    simp [Matrix.mul_apply,constanteMat,Finset.sum_mul,mul_assoc]

theorem stein_lista_inclinada (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) (a : ι) (l : List ι) :
    let M := inclina L (potencial (ι:=ι))
    M (monomioLista (a::l)) =
      ((eligeOcurrencia l).map (fun y => matrizInclinada A a y.1 * M (monomioLista y.2))).sum := by
  let M := inclina L (potencial (ι:=ι))
  let E := (1+(PowerSeries.X : Serie) • constanteMat A)⁻¹
  have he (i : ι) : M (derivaFila A i (monomioLista l)) =
      ((eligeOcurrencia l).map (fun y => PowerSeries.C (A i y.1) * M (monomioLista y.2))).sum := by
    rw [deriva_monomio,map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    change M (MvPolynomial.C (A i y.1) * _) = _
    rw [← MvPolynomial.smul_eq_C_mul,map_smul,PowerSeries.smul_eq_C_mul]
  have hh := congrFun (momentos_resueltos A L h (monomioLista l)) a
  change M (monomioLista (a::l)) = ∑ i, E a i * M (derivaFila A i (monomioLista l)) at hh
  dsimp only
  rw [show inclina L potencial (monomioLista (a::l)) = _ from hh]
  simp_rw [he]
  exact suma_pesos E A a Prod.fst (fun y => M (monomioLista y.2)) (eligeOcurrencia l)

/-- Toda contracción bajo la inclinación es la regla de Wick de la covarianza resolvente,
multiplicada por la masa común de la inclinación. -/
theorem wick_inclinado (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) (p : ℕ) (l : List ι)
    (hl : l.length = 2*p) : inclina L potencial (monomioLista l) =
      inclina L potencial 1 * wick (matrizInclinada A) p l := by
  induction p generalizing l with
  | zero =>
    have he : l = [] := by simpa using hl
    simp [he,monomioLista,wick]
  | succ p ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [stein_lista_inclinada A L h,wick,← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      have hh := longitud_quita hy
      rw [ih y.2 (by simp only [List.length_cons] at hl; omega)]
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem derivada_inclina (L : Pol ι →ₗ[ℝ] ℝ) (V P : Pol ι) :
    PowerSeries.derivativeFun (inclina L V P) = inclina L V (V*P) := by
  ext k
  rw [PowerSeries.coeff_derivativeFun,coef_inclina,coef_inclina,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  rw [show P*(V^k*V)=(V*P)*V^k by ring]
  have hn : (k+1 : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp

theorem ecuacion_masa (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) :
    let H := inclina L potencial 1
    2 * PowerSeries.derivativeFun H = -H * (matrizInclinada A).trace := by
  dsimp only
  rw [derivada_inclina,mul_one,potencial,map_smul,map_sum]
  have he (i : ι) : inclina L potencial ((MvPolynomial.X i)^2) =
      inclina L potencial 1 * matrizInclinada A i i := by
    simpa [monomioLista,wick,eligeOcurrencia,pow_two] using wick_inclinado A L h 1 [i,i] rfl
  change 2 * ((-1/2 : ℝ) • ∑ i, inclina L potencial ((MvPolynomial.X i)^2)) = _
  simp_rw [he]
  rw [← mul_sum,← Nat.cast_ofNat (R := Serie) (n:=2),← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  norm_num [Matrix.trace,potencial]

end Erdos725.Articulo1.Diagramas
