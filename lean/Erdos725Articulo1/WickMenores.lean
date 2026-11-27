import Erdos725Articulo1.MenoresBiyectivos

open Finset Matrix

namespace Erdos725.Articulo1.Diagramas

/-- Emparejamiento completo de las ocurrencias, representado por la operación de tomar pareja. -/
def Pareo (α : Type*) := {p : α → α // Function.Involutive p ∧ ∀ x, p x ≠ x}

noncomputable instance {α : Type*} [Fintype α] : Fintype (Pareo α) := by
  classical
  unfold Pareo
  infer_instance

def Cruzado {α β : Type*} (p : Pareo (α ⊕ β)) : Prop :=
  (∀ a : α, ∃ b : β, p.val (.inl a) = .inr b) ∧
  (∀ b : β, ∃ a : α, p.val (.inr b) = .inl a)

private def deBiy {α β : Type*} (e : α ≃ β) : Pareo (α ⊕ β) :=
  ⟨Sum.elim (fun a => Sum.inr (e a)) (fun b => Sum.inl (e.symm b)),
    (by rintro (a | b) <;> simp), (by rintro (a | b) <;> simp)⟩

private theorem cruza_deBiy {α β : Type*} (e : α ≃ β) : Cruzado (deBiy e) :=
  ⟨fun a => ⟨e a,rfl⟩, fun b => ⟨e.symm b,rfl⟩⟩

private noncomputable def aBiy {α β : Type*} (p : Pareo (α ⊕ β)) (h : Cruzado p) : α ≃ β where
  toFun a := (h.1 a).choose
  invFun b := (h.2 b).choose
  left_inv a := by
    apply Sum.inl.inj (β := β)
    rw [← (h.2 _).choose_spec, ← (h.1 a).choose_spec, p.property.1]
  right_inv b := by
    apply Sum.inr.inj (α := α)
    rw [← (h.1 _).choose_spec, ← (h.2 b).choose_spec, p.property.1]

/-- Los emparejamientos de columnas con filas equivalen exactamente a las biyecciones. -/
noncomputable def pareosCruzadosEquiv (α β : Type*) :
    {p : Pareo (α ⊕ β) // Cruzado p} ≃ (α ≃ β) where
  toFun p := aBiy p.val p.property
  invFun e := ⟨deBiy e, cruza_deBiy e⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    cases x with
    | inl a => exact (p.property.1 a).choose_spec.symm
    | inr b => exact (p.property.2 b).choose_spec.symm
  right_inv e := by
    ext a
    exact Sum.inr.inj ((cruza_deBiy e).1 a).choose_spec.symm

/-- Peso de Wick para el bloque bipartito. Cada arista cruzada recibe su peso en la columna.
Una pareja del mismo lado aporta cero, como las entradas de los dos bloques diagonales. -/
def pesoBipartito {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (B : β → α → R) (p : Pareo (α ⊕ β)) : R :=
  (∏ a, (p.val (.inl a)).elim (fun _ => 0) (fun b => B b a)) *
  ∏ b : β, (p.val (.inr b)).elim (fun _ => 1) (fun _ => 0)

private theorem peso_deBiy {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (B : β → α → R) (e : α ≃ β) : pesoBipartito B (deBiy e) = ∏ a, B (e a) a := by
  simp [pesoBipartito, deBiy]

theorem peso_cero_si_no_cruza {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (B : β → α → R) (p : Pareo (α ⊕ β)) (h : ¬ Cruzado p) : pesoBipartito B p = 0 := by
  classical
  by_contra hn
  apply h
  constructor
  · intro a
    cases hp : p.val (.inl a) with
    | inl a' =>
      apply False.elim (hn ?_)
      unfold pesoBipartito
      rw [prod_eq_zero (mem_univ a) (by simp [hp]),zero_mul]
    | inr b => exact ⟨b,rfl⟩
  · intro b
    cases hp : p.val (.inr b) with
    | inl a => exact ⟨a,rfl⟩
    | inr b' =>
      apply False.elim (hn ?_)
      unfold pesoBipartito
      rw [prod_eq_zero (mem_univ b) (by simp [hp]),mul_zero]

theorem wick_bipartito_eq_suma_biy {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (B : β → α → R) : (∑ p : Pareo (α ⊕ β), pesoBipartito B p) =
    ∑ e : α ≃ β, ∏ a, B (e a) a := by
  classical
  let e := pareosCruzadosEquiv α β
  calc
    _ = ∑ p : {p : Pareo (α ⊕ β) // Cruzado p}, pesoBipartito B p.val := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun p => Cruzado p) (pesoBipartito B)]
      have hz : (∑ p : {p : Pareo (α ⊕ β) // ¬Cruzado p}, pesoBipartito B p.val) = 0 :=
        sum_eq_zero (fun p _ => peso_cero_si_no_cruza B p.val p.property)
      rw [hz, add_zero]
    _ = _ := by
      rw [← e.symm.sum_comp (fun p => pesoBipartito B p.val)]
      exact sum_congr rfl (fun i _ => peso_deBiy B i)

/-- Evaluación finita del producto de los factores (1+w) por la regla de Wick para z B₀.
Los conjuntos I,V especifican los factores en que se elige w. -/
noncomputable def wickMultiafin {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ) (z : ℝ) : ℝ :=
  ∑ I : Finset (Fin K), ∑ V : Finset (Fin K), ∑ p : Pareo (↥I ⊕ ↥V),
    pesoBipartito (fun (v : ↥V) (i : ↥I) => z*b v.val i.val) p

/-- Identificación del lado izquierdo de Wick con ℛ_b [ap_colas.tex:90–94]. -/
theorem wickMultiafin_eq_polinomio {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ) (z : ℝ) :
    wickMultiafin b z = polinomioMenores b z := by
  classical
  unfold wickMultiafin polinomioMenores
  apply sum_congr rfl
  intro I _
  rw [sumaMenores_eq_permanentes,mul_sum]
  apply sum_congr rfl
  intro V _
  rw [wick_bipartito_eq_suma_biy, permanenteMenor, mul_sum]
  apply sum_congr rfl
  intro e _
  simp [prod_mul_distrib]

/-- Versión en un anillo de coeficientes arbitrario; para R=ℝ⟦X⟧ y z=X la igualdad
es una identidad formal, coeficiente a coeficiente. -/
theorem wickMultiafin_escalar {K : ℕ} {R : Type*} [CommRing R] (f : ℝ →+* R)
    (b : Matrix (Fin K) (Fin K) ℝ) (z : R) :
    (∑ I : Finset (Fin K), ∑ V : Finset (Fin K), ∑ p : Pareo (↥I ⊕ ↥V),
      pesoBipartito (fun (v : ↥V) (i : ↥I) => z * f (b v.val i.val)) p) =
    ∑ I : Finset (Fin K), z^I.card * f (sumaMenores b I) := by
  classical
  apply sum_congr rfl
  intro I _
  rw [sumaMenores_eq_permanentes,map_sum,mul_sum]
  apply sum_congr rfl
  intro V _
  rw [wick_bipartito_eq_suma_biy, permanenteMenor, map_sum, mul_sum]
  apply sum_congr rfl
  intro e _
  simp [prod_mul_distrib]

end Erdos725.Articulo1.Diagramas
