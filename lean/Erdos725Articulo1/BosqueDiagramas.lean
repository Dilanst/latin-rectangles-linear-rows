import Erdos725Articulo1.CuentaExceso

open Finset

namespace Erdos725.Articulo1.Diagramas

/-- A cada vértice se le asigna un padre anterior, o se le declara raíz. -/
inductive BosqueOrdenado : ℕ → Type
  | vacio : BosqueOrdenado 0
  | agrega {v : ℕ} (T : BosqueOrdenado v) (padre : Option (Fin v)) : BosqueOrdenado (v+1)

def BosqueOrdenado.raices : {v : ℕ} → BosqueOrdenado v → ℕ
  | _, .vacio => 0
  | _, .agrega T none => T.raices+1
  | _, .agrega T (some _) => T.raices

def BosqueOrdenado.aristas : {v : ℕ} → BosqueOrdenado v → ℕ
  | _, .vacio => 0
  | _, .agrega T none => T.aristas
  | _, .agrega T (some _) => T.aristas+1

theorem cuenta_bosque {v : ℕ} (T : BosqueOrdenado v) : T.raices+T.aristas = v := by
  induction T with
  | vacio => rfl
  | agrega T p ih => cases p <;> simp [BosqueOrdenado.raices,BosqueOrdenado.aristas] <;> omega

def pesoBosque {ι : Type*} (w : ι → ι → ℝ) : {v : ℕ} → BosqueOrdenado v → (Fin v → ι) → ℝ
  | _, .vacio, _ => 1
  | _, .agrega T none, f => pesoBosque w T (Fin.init f)
  | v+1, .agrega T (some j), f => pesoBosque w T (Fin.init f) * w (f j.castSucc) (f (Fin.last v))

theorem peso_no_neg {ι : Type*} {w : ι → ι → ℝ} (h : ∀ i j, 0≤w i j) {v : ℕ}
    (T : BosqueOrdenado v) (f : Fin v → ι) : 0≤pesoBosque w T f := by
  induction T with
  | vacio => exact zero_le_one
  | agrega T p ih =>
    cases p with
    | none => exact ih _
    | some i => exact mul_nonneg (ih _) (h _ _)

private theorem suma_tuplas {ι : Type*} [Fintype ι] {v : ℕ} (f : (Fin (v+1) → ι) → ℝ) :
    (∑ t, f t) = ∑ t : Fin v → ι, ∑ a : ι, f (Fin.snoc t a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (v+1) => ι)) f,Fintype.sum_prod_type,sum_comm]
  rfl

/-- Suma exacta sobre todas las etiquetas del bosque, acotada por un factor por raíz y otro por arista. -/
theorem suma_bosque {ι : Type*} [Fintype ι] {w : ι → ι → ℝ} {d : ℝ}
    (hw : ∀ i j, 0≤w i j) (hd : 0≤d) (hs : ∀ i, ∑ j, w i j ≤ d) {v : ℕ} (T : BosqueOrdenado v) :
    (∑ f : Fin v → ι, pesoBosque w T f) ≤ (Fintype.card ι:ℝ)^T.raices * d^T.aristas := by
  induction T with
  | vacio => simp [pesoBosque,BosqueOrdenado.raices,BosqueOrdenado.aristas]
  | @agrega v T p ih =>
    rw [suma_tuplas]
    cases p with
    | none =>
      simp only [pesoBosque,Fin.init_snoc,BosqueOrdenado.raices,BosqueOrdenado.aristas,
        sum_const,card_univ,nsmul_eq_mul,← mul_sum,pow_succ]
      calc
        _ ≤ (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)^T.raices*d^T.aristas) := by gcongr
        _ = _ := by ring
    | some i =>
      simp only [pesoBosque,Fin.init_snoc,Fin.snoc_castSucc,Fin.snoc_last,
        BosqueOrdenado.raices,BosqueOrdenado.aristas,← mul_sum]
      calc
        _ ≤ ∑ f : Fin v → ι, pesoBosque w T f * d := sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left (hs _) (peso_no_neg hw _ _)
        _ = _ := (sum_mul ..).symm
        _ ≤ ((Fintype.card ι:ℝ)^T.raices*d^T.aristas)*d := mul_le_mul_of_nonneg_right ih hd
        _ = _ := by rw [pow_succ]; ring

/-- Los factores fuera del bosque se controlan por su cota uniforme, incluidos los lazos. -/
theorem suma_diagrama {ι : Type*} [Fintype ι] {w : ι → ι → ℝ} {d a : ℝ}
    (hw : ∀ i j, 0≤w i j) (hd : 0≤d) (ha : 0≤a) (hs : ∀ i, ∑ j, w i j ≤ d) (hh : ∀ i j, w i j ≤ a)
    {v q : ℕ} (T : BosqueOrdenado v) (e : Fin q → Fin v × Fin v) :
    (∑ f : Fin v → ι, pesoBosque w T f * ∏ j, w (f (e j).1) (f (e j).2)) ≤
      (Fintype.card ι:ℝ)^T.raices*d^T.aristas*a^q := by
  calc
    _ ≤ ∑ f : Fin v → ι, pesoBosque w T f * a^q := by
      apply sum_le_sum
      intro f _
      apply mul_le_mul_of_nonneg_left _ (peso_no_neg hw _ _)
      simpa using (prod_le_prod (s:=univ) (fun (j : Fin q) _ => hw (f (e j).1) (f (e j).2))
        (fun j _ => hh (f (e j).1) (f (e j).2)))
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (suma_bosque hw hd hs T) (pow_nonneg ha _)

end Erdos725.Articulo1.Diagramas
