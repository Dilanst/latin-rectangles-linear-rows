/-
Artículo 1. Definiciones y enunciados para la revisión del autor, edición v6.
Referencias a paper_en/partes. La huella de este archivo figura en LEEME.md.
-/
import Mathlib

open Finset Matrix

namespace Erdos725.Articulo1

/-! ## 1. Rectángulos latinos y normalizaciones -/

/-- `σ r i` es el símbolo de la fila `r` en la columna `i`. Dos filas distintas no repiten símbolo en
ninguna columna [identidades.tex:3-5]. -/
def EsLatino {k n : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) : Prop :=
  ∀ r r' : Fin k, r ≠ r' → ∀ i : Fin n, σ r i ≠ σ r' i

instance {k n : ℕ} : DecidablePred (EsLatino (k := k) (n := n)) := fun σ => by
  unfold EsLatino; infer_instance

/-- Los rectángulos latinos `k × n` y su número `L k n` = L_{k,n} [identidades.tex:5-6]. -/
def Lat (k n : ℕ) : Finset (Fin k → Equiv.Perm (Fin n)) := univ.filter EsLatino

def L (k n : ℕ) : ℕ := (Lat k n).card

/-- Normalización de Li, ecuación (1) del artículo [intro.tex:21-24]. Para `k ≤ n`. -/
noncomputable def Atilde (k n : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ k * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ n *
    Real.exp (((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) - k) / 2)

/-- 𝔣⁰, g, ψ, φ y Φₙ [intro.tex:33-36 y 56]. -/
noncomputable def f0 (τ : ℝ) : ℝ := -τ * (1 + τ) / (6 * (1 - τ) ^ 2)
noncomputable def gg (τ : ℝ) : ℝ := τ / (1 - τ)
noncomputable def psi (τ : ℝ) : ℝ := f0 τ + gg τ ^ 2 / 2
noncomputable def phi (x : ℝ) : ℝ := (1 / (1 - x) + 3 * Real.log (1 - x) - 1 + 2 * x) / 6
noncomputable def PhiN (n k : ℕ) : ℝ := (∑ m ∈ range k, f0 ((m : ℝ) / n)) / n

/-- R′_{k,n} de Hasheminezhad y McKay, ecuación (2) [intro.tex:73-75]. -/
noncomputable def Rprima (k n : ℕ) : ℝ :=
  (n.descFactorial k : ℝ) ^ (2 * n) * (((n - k) * n).factorial : ℝ) * (n.factorial : ℝ) ^ k /
      ((n ^ 2).factorial : ℝ) * (1 - 1 / (n : ℝ)) ^ ((k : ℝ) * ((n : ℝ) - 1) / 2)

/-! ## 2. Enunciados principales -/

/-- Teorema 1.1, rango lineal [intro.tex:38-45]. -/
def TeoremaA : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ nA : ℕ, ∃ CA : ℝ, ∀ n k : ℕ, nA ≤ n → 1 ≤ k → (k : ℝ) ≤ c * n →
    |Real.log ((L k n : ℝ) / Atilde k n) - (∑ m ∈ range k, psi ((m : ℝ) / n)) / n|
        ≤ CA * (k : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ∧
    |Real.log ((L k n : ℝ) / Atilde k n) - phi ((k : ℝ) / n)|
        ≤ CA * (k : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)

/-- Teorema 1.1, última frase: con k = ⌊cn⌋, L = Ã e^{φ(c)} (1 + O(n^{-1/2})) [intro.tex:46-47]. -/
def TeoremaA_suelo : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ n0 : ℕ, ∃ C : ℝ, ∀ n : ℕ, n0 ≤ n →
    |(L ⌊c * n⌋₊ n : ℝ) / (Atilde ⌊c * n⌋₊ n * Real.exp (phi c)) - 1| ≤ C / Real.sqrt n

/-- Teorema 1.2, refinamiento sublineal [intro.tex:57-64]. -/
def TeoremaS : Prop :=
  ∃ nS : ℕ, ∃ CS : ℝ, ∀ n k : ℕ, nS ≤ n → 1 ≤ k → 4 * k ≤ n →
    |Real.log ((L k n : ℝ) / Atilde k n) - PhiN n k|
        ≤ CS * ((k : ℝ) / (n : ℝ) ^ 2 + (k : ℝ) ^ 3 / (n : ℝ) ^ 3) ∧
    |Real.log ((L k n : ℝ) / Atilde k n) + (k : ℝ) * ((k : ℝ) - 1) / (12 * (n : ℝ) ^ 2)|
        ≤ CS * ((k : ℝ) / (n : ℝ) ^ 2 + (k : ℝ) ^ 3 / (n : ℝ) ^ 3)

/-- Corolario 1.3(a) [intro.tex:81-82]. -/
def CorolarioHM_a : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ nA : ℕ, ∃ C : ℝ, ∀ n k : ℕ, nA ≤ n → 1 ≤ k → (k : ℝ) ≤ c * n →
    |Real.log ((L k n : ℝ) / Rprima k n) - (k : ℝ) / (12 * (n : ℝ))|
      ≤ C * (k : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)

/-- Corolario 1.3(b) [intro.tex:83-84]. -/
def CorolarioHM_b : Prop :=
  ∃ nS : ℕ, ∃ C : ℝ, ∀ n k : ℕ, nS ≤ n → 1 ≤ k → 4 * k ≤ n →
    |Real.log ((L k n : ℝ) / Rprima k n) - (k : ℝ) / (12 * (n : ℝ))|
      ≤ C * ((k : ℝ) / (n : ℝ) ^ 2 + (k : ℝ) ^ 3 / (n : ℝ) ^ 3)

/-- Corolario 1.3, última frase: si k/n → x ∈ [0,1), entonces L/R′ → e^{x/12} [intro.tex:86]. -/
def CorolarioHM_limite : Prop :=
  ∀ (k : ℕ → ℕ) (x : ℝ), 0 ≤ x → x < 1 →
    Filter.Tendsto (fun n : ℕ => (k n : ℝ) / n) Filter.atTop (nhds x) →
    Filter.Tendsto (fun n : ℕ => (L (k n) n : ℝ) / Rprima (k n) n) Filter.atTop
      (nhds (Real.exp (x / 12)))

/-! ## 3. Comprobaciones de fidelidad (fase 1) -/

theorem L_cero (n : ℕ) : L 0 n = 1 := by
  classical
  have h : Lat 0 n = Finset.univ := by
    apply Finset.ext
    intro σ
    simp [Lat, EsLatino]
  simp [L, h]

theorem L_uno (n : ℕ) : L 1 n = n.factorial := by
  classical
  have h : Lat 1 n = Finset.univ := by
    apply Finset.ext
    intro σ
    simp [Lat, EsLatino]
  simp [L, h, Fintype.card_perm]

theorem Atilde_cero (n : ℕ) : Atilde 0 n = 1 := by
  simp [Atilde]

private theorem paso_atilde (k n : ℕ) (hk : k < n) :
    Atilde (k + 1) n = Atilde k n * ((n.factorial : ℝ) * (1 - (k : ℝ) / n) ^ n *
      Real.exp ((k : ℝ) / ((n : ℝ) - k) / 2)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnk : (k : ℝ) < n := by exact_mod_cast hk
  have hsub : (n : ℝ) - k ≠ 0 := ne_of_gt (sub_pos.mpr hnk)
  have hstep : n - k = n - (k + 1) + 1 := by omega
  have hcast : ((n - (k + 1) : ℕ) : ℝ) + 1 = (n : ℝ) - k := by
    rw [Nat.cast_sub (show k + 1 ≤ n by omega), Nat.cast_add, Nat.cast_one]
    ring
  have hH : (harmonic (n-k) : ℝ) = (harmonic (n-(k+1)) : ℝ) + ((n : ℝ) - k)⁻¹ := by
    conv_lhs => rw [hstep, harmonic_succ]
    push_cast
    rw [hcast]
  have hp : (n.descFactorial (k+1) : ℝ) / (n : ℝ)^(k+1) =
      ((n.descFactorial k : ℝ) / (n : ℝ)^k) * (1 - (k : ℝ) / n) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk.le, pow_succ]
    field_simp [hn]
  have he : ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n-(k+1)) : ℝ)) - (k+1 : ℕ)) / 2 =
      ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n-k) : ℝ)) - k) / 2 +
      (k : ℝ) / ((n : ℝ)-k) / 2 := by
    rw [hH, Nat.cast_add, Nat.cast_one]
    field_simp [hsub]
    ring
  unfold Atilde
  rw [hp, he, Real.exp_add, mul_pow, pow_succ (n.factorial : ℝ) k]
  ring

theorem Atilde_uno (n : ℕ) (hn : 1 ≤ n) : Atilde 1 n = n.factorial := by
  simpa [Atilde_cero] using paso_atilde 0 n (by omega)

theorem Atilde_eq_prod (k n : ℕ) (hk : k ≤ n) :
    Atilde k n = ∏ m ∈ range k, ((n.factorial : ℝ) * (1 - (m : ℝ) / n) ^ n *
      Real.exp ((m : ℝ) / ((n : ℝ) - m) / 2)) := by
  induction k with
  | zero => simp [Atilde_cero]
  | succ k ih =>
    rw [prod_range_succ, paso_atilde k n (by omega), ih (by omega)]

theorem Atilde_pos (k n : ℕ) (hk : k ≤ n) (hn : 2 ≤ n) : 0 < Atilde k n := by
  rw [Atilde_eq_prod k n hk]
  apply Finset.prod_pos
  intro m hm
  have hmn : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hk
  have hr : (m : ℝ) < n := by exact_mod_cast hmn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hd : (0 : ℝ) < 1 - (m : ℝ)/n := sub_pos.mpr ((div_lt_one hn').mpr hr)
  positivity

theorem Rprima_pos (k n : ℕ) (hk : k ≤ n) (hn : 2 ≤ n) : 0 < Rprima k n := by
  have hd : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr hk
  have hdesc : (0 : ℝ) < n.descFactorial k := by exact_mod_cast hd
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hbase : (0 : ℝ) < 1 - 1/(n : ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < n)).mpr hn')
  have hfac (i : ℕ) : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  unfold Rprima
  exact mul_pos (div_pos (mul_pos (mul_pos (pow_pos hdesc _) (hfac _)) (pow_pos (hfac _) _))
    (hfac _)) (Real.rpow_pos_of_pos hbase _)

theorem L_pos (k n : ℕ) (hk : k ≤ n) : 0 < L k n := by
  cases n with
  | zero =>
    have h : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [h, L_cero]
  | succ n =>
    apply Finset.card_pos.mpr
    let σ : Fin k → Equiv.Perm (Fin (n + 1)) := fun r => Equiv.addRight (Fin.castLE hk r)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro r r' hrs i heq
    apply hrs
    change i + Fin.castLE hk r = i + Fin.castLE hk r' at heq
    have heq' := add_left_cancel heq
    exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq')

/-! ## 4. Hipótesis con nombre -/

/-- Matriz de orden `K` con todas las entradas `1/K`. -/
noncomputable def U (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun _ _ => 1 / (K : ℝ)

-- Norma de operador del espacio euclídeo, con su ámbito explícito.
open scoped Matrix.Norms.L2Operator

/-- 𝓔(Q) = log(K^K per Q / K!) + ½ log det(I − bᵀb), con b = Q − U_K [base.tex:4-8]. -/
noncomputable def calE {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  let b := Q - U K
  Real.log ((K : ℝ) ^ K * Q.permanent / (K.factorial : ℝ)) + Real.log (1 - bᵀ * b).det / 2

/-- 𝔣ₑ(KQ) de (L*): 𝔣(1) por la ecuación (3) más h″(1)/(2h(1)), con h(s) = det(I − s²B)^{-1/2}
[base.tex:12-19]. Se usa la forma cerrada h″(1)/h(1) = tr BG + 2 tr B²G² + (tr BG)², con
G = (I − B)⁻¹ [clase_b.tex:2-4]; al quitar la hipótesis hay que probar esa igualdad. -/
noncomputable def fe {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  let b := Q - U K
  let B := bᵀ * b
  let G := (1 - B)⁻¹
  let B0 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ := Matrix.fromBlocks 0 b bᵀ 0
  let C := B0 * (1 + B0)⁻¹
  (K : ℝ) * (-(3 / 4) * ∑ a, C a a ^ 2 + ∑ a, ∑ a', (C a a * C a a' * C a' a' / 2 + C a a' ^ 3 / 3)) +
    ((B * G).trace + 2 * (B ^ 2 * G ^ 2).trace + (B * G).trace ^ 2) / 2

/-- (L*) de m5, tal como la enuncia la Sección 2 del artículo 1 [base.tex:9-20]. -/
def HipLestrella : Prop :=
  ∀ M0 γ : ℝ, 1 ≤ M0 → 0 < γ → γ ≤ 1 → ∃ K0 : ℕ, ∃ CE : ℝ, ∀ K : ℕ, K0 ≤ K →
    ∀ Q : Matrix (Fin K) (Fin K) ℝ, Q ∈ doublyStochastic ℝ (Fin K) →
      (∀ i j, Q i j ≤ M0 / K) → ‖Q - U K‖ ≤ 1 - γ →
      |calE Q - fe Q / K| ≤ CE / (K : ℝ) ^ 2

/-- Emparejamientos perfectos de una máscara binaria (`M i j`: la casilla (i,j) está en el soporte).
Su número es el permanente de la matriz 0-1; hay que probar esa igualdad con `Matrix.permanent`. -/
def Emparejamientos {n : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M] :
    Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ i, M i (σ i)

/-- La matriz 0-1 de la máscara. -/
def matriz {n : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if M i j then 1 else 0

/-- El producto de la definición de Mathlib usa la permutación en el índice de fila. -/
theorem card_emparejamientos_eq_permanent {n : ℕ} (M : Fin n → Fin n → Prop)
    [DecidableRel M] : ((Emparejamientos M).card : ℝ) = (matriz M).permanent := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  unfold Emparejamientos
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ i, M i (σ i)
  · simp [h, matriz, Matrix.transpose_apply]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [matriz, Matrix.transpose_apply, hi]

/-- Lema 6.1, una y dos casillas de una máscara regular [casillas.tex:2-14]. En la fase 4 es una
hipótesis; el artículo lo deduce de (T), H.7, H.8, la estabilidad de la clase y el Lema 2.1. -/
def HipCasillas : Prop :=
  ∀ M0 γ : ℝ, 1 ≤ M0 → 0 < γ → γ ≤ 1 → ∃ nU : ℕ, ∃ CU : ℝ, ∀ n ℓ : ℕ, nU ≤ n →
    ∀ (M : Fin n → Fin n → Prop) [DecidableRel M],
      (∀ i, (univ.filter (M i)).card = ℓ) → (∀ j, (univ.filter fun i => M i j).card = ℓ) →
      (n : ℝ) / ℓ ≤ M0 → ‖(1 / (ℓ : ℝ)) • matriz M - U n‖ ≤ 1 - γ →
      (∀ i j, M i j → ∃ θ : ℝ, |θ| ≤ CU / n ∧
        (((Emparejamientos M).filter fun σ => σ i = j).card : ℝ) / (Emparejamientos M).card
          = (1 + θ) / ℓ) ∧
      (∀ i j i' j', M i j → M i' j' → i ≠ i' → j ≠ j' → ∃ θ : ℝ, |θ| ≤ CU / n ∧
        (((Emparejamientos M).filter fun σ => σ i = j ∧ σ i' = j').card : ℝ) /
          (Emparejamientos M).card = (1 + θ) / (ℓ : ℝ) ^ 2)

/-- Teorema de Brégman para máscaras binarias [bueno.tex:42]: el número de emparejamientos es a lo
sumo ∏ᵢ (rᵢ!)^{1/rᵢ}, con rᵢ las casillas de la fila i. -/
def HipBregman : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → Prop) [DecidableRel M],
    ((Emparejamientos M).card : ℝ) ≤
      ∏ i, (((univ.filter (M i)).card.factorial : ℝ) ^ (1 / ((univ.filter (M i)).card : ℝ)))

def TeoremaS_orden : Prop :=
  ∃ n0 : ℕ, ∃ C : ℝ, ∀ n k : ℕ, n0 ≤ n → 1 ≤ k → 4 * k ≤ n →
    ∃ ε : ℝ, |ε| ≤ C * (1 / (k : ℝ) + (k : ℝ) / n) ∧
      Real.log ((L k n : ℝ) / Atilde k n) = -((k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 2)) * (1 + ε)

end Erdos725.Articulo1
