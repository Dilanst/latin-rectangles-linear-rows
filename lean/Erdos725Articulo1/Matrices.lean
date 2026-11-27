import Erdos725Articulo1.Codegrados

open Finset Matrix

namespace Erdos725.Articulo1

/-- Matriz de los símbolos usados [identidades.tex:8–10]. -/
noncomputable def Ocupada {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := of fun i j => if j ∈ Simbolos σ i then 1 else 0

noncomputable def Centrada {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := (1 / ((n : ℝ) - m)) • matriz (Residual σ) - U n

noncomputable def Razon (m n : ℕ) : ℝ := m / ((n : ℝ) - m)

variable {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}

theorem residual_iff_no_usado (i j : Fin n) : Residual σ i j ↔ j ∉ Simbolos σ i := by
  simp [Residual, Simbolos]

theorem centrada_entrada (h : m < n) (i j : Fin n) :
    Centrada σ i j = if j ∈ Simbolos σ i then -1 / (n : ℝ) else Razon m n / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  by_cases hij : j ∈ Simbolos σ i <;>
    simp [Centrada, U, matriz, residual_iff_no_usado, hij, Razon, smul_eq_mul] <;>
    field_simp
  ring

/-- Identidad matricial del lema 3.1(b) [identidades.tex:23–24]. -/
theorem centrada_matriz (h : m < n) :
    Centrada σ = (1 / ((n : ℝ) - m)) • ((m : ℝ) • U n - Ocupada σ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  ext i j
  rw [centrada_entrada h]
  by_cases hij : j ∈ Simbolos σ i <;>
    simp [Ocupada, U, Razon, hij, smul_eq_mul] <;> field_simp
  ring

private theorem suma_indicador {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (∑ j, if j ∈ s then (1 : ℝ) else 0) = s.card := by
  simp

theorem suma_ocupada_fila (hσ : EsLatino σ) (i : Fin n) :
    ∑ j, Ocupada σ i j = m :=
  (suma_indicador (Simbolos σ i)).trans (by rw [card_simbolos hσ])

theorem suma_ocupada_columna (hσ : EsLatino σ) (j : Fin n) :
    ∑ i, Ocupada σ i j = m := by
  simpa [Ocupada, Finset.sum_ite] using congrArg Nat.cast (card_columnas_simbolo hσ j)

private theorem centrada_coord (h : m < n) (i j : Fin n) :
    Centrada σ i j = ((m : ℝ) / n - Ocupada σ i j) / ((n : ℝ) - m) := by
  rw [centrada_matriz h]
  simp [U, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem suma_centrada_aux (h : m < n) (a : Fin n → ℝ) (ha : ∑ i, a i = m) :
    ∑ i, ((m : ℝ) / n - a i) / ((n : ℝ) - m) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← sum_div, sum_sub_distrib, ha]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem centrada_fila_cero (hσ : EsLatino σ) (h : m < n) (i : Fin n) :
    ∑ j, Centrada σ i j = 0 := by
  simp_rw [centrada_coord h]
  exact suma_centrada_aux h _ (suma_ocupada_fila hσ i)

theorem centrada_columna_cero (hσ : EsLatino σ) (h : m < n) (j : Fin n) :
    ∑ i, Centrada σ i j = 0 := by
  simp_rw [centrada_coord h]
  exact suma_centrada_aux h _ (suma_ocupada_columna hσ j)

theorem cuadrado_entrada (h : m < n) (i j : Fin n) :
    Centrada σ i j ^ 2 = (Razon m n ^ 2 + (1 - Razon m n ^ 2) * Ocupada σ i j) / (n : ℝ)^2 := by
  rw [centrada_entrada h]
  by_cases hij : j ∈ Simbolos σ i <;> simp [hij, Ocupada, div_pow]

theorem suma_cubos (hσ : EsLatino σ) (h : m < n) :
    ∑ i, ∑ j, Centrada σ i j ^ 3 = ((m : ℝ) / n) * (Razon m n ^ 2 - 1) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  have entry (i j : Fin n) : Centrada σ i j ^ 3 =
      (Razon m n / n)^3 - ((Razon m n / n)^3 + (1 / (n : ℝ))^3) * Ocupada σ i j := by
    rw [centrada_entrada h]
    by_cases hij : j ∈ Simbolos σ i <;> simp [hij, Ocupada]
    ring
  simp_rw [entry, sum_sub_distrib, ← mul_sum, suma_ocupada_fila hσ]
  simp [Razon]
  field_simp
  ring

private theorem inter_producto (i j : Fin n) :
    ∑ s, Ocupada σ i s * Ocupada σ j s = (Codigo σ i j : ℝ) := by
  rw [Codigo, ← suma_indicador]
  apply sum_congr rfl
  intro s _
  by_cases hi : s ∈ Simbolos σ i <;> by_cases hj : s ∈ Simbolos σ j <;>
    simp [Ocupada, hi, hj]

/-- La fórmula para todas las entradas de b bᵀ incluye la diagonal [identidades.tex:25–26]. -/
theorem gram_codigo (hσ : EsLatino σ) (h : m < n) (i j : Fin n) :
    (Centrada σ * (Centrada σ)ᵀ) i j =
      ((Codigo σ i j : ℝ) - (m : ℝ)^2 / n) / ((n : ℝ) - m)^2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Matrix.mul_apply]
  simp only [transpose_apply, centrada_coord h]
  have step (s : Fin n) :
      ((m : ℝ)/n - Ocupada σ i s) / ((n : ℝ)-m) *
        (((m : ℝ)/n - Ocupada σ j s) / ((n : ℝ)-m)) =
      (Ocupada σ i s * Ocupada σ j s - ((m : ℝ)/n) * Ocupada σ i s -
        ((m : ℝ)/n) * Ocupada σ j s + ((m : ℝ)/n)^2) / ((n : ℝ)-m)^2 := by
    rw [div_mul_div_comm, ← pow_two]
    congr 1
    ring
  simp_rw [step]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    inter_producto, suma_ocupada_fila hσ, suma_ocupada_fila hσ]
  congr 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem gram_diagonal (hσ : EsLatino σ) (h : m < n) (i : Fin n) :
    (Centrada σ * (Centrada σ)ᵀ) i i = Razon m n / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  rw [gram_codigo hσ h]
  simp [Codigo, card_simbolos hσ, Razon]
  field_simp

theorem traza_gram (hσ : EsLatino σ) (h : m < n) :
    ((Centrada σ)ᵀ * Centrada σ).trace = Razon m n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, diag_apply, gram_diagonal hσ h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

noncomputable def Energia {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ((Codigo σ i j : ℝ) - (m : ℝ)^2 / n)^2

/-- Segunda identidad de traza del lema 3.1(c) [identidades.tex:25–26]. -/
theorem traza_gram_cuadrado (hσ : EsLatino σ) (h : m < n) :
    (((Centrada σ)ᵀ * Centrada σ)^2).trace =
      Razon m n ^ 2 / n + Energia σ / ((n : ℝ)-m)^4 := by
  let b := Centrada σ
  let T := b * bᵀ
  have symmT : Tᵀ = T := by simp [T]
  have hdiag (i : Fin n) : (T^2) i i = (Razon m n / n)^2 +
      (∑ j ∈ univ.erase i, ((Codigo σ i j : ℝ) - (m : ℝ)^2/n)^2) / ((n : ℝ)-m)^4 := by
    rw [pow_two, Matrix.mul_apply, ← sum_erase_add _ _ (mem_univ i)]
    rw [add_comm]
    apply congrArg₂ (· + ·)
    · change (b * bᵀ) i i * (b * bᵀ) i i = _
      simp [b, gram_diagonal hσ h, pow_two]
    · rw [sum_div]
      apply sum_congr rfl
      intro j _
      have he : T j i = T i j := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N i j) symmT
      rw [he]
      change (b * bᵀ) i j * (b * bᵀ) i j = _
      rw [show (b * bᵀ) i j = _ from gram_codigo hσ h i j]
      rw [← pow_two, div_pow, ← pow_mul]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = (bᵀ * ((b * bᵀ) * b)).trace := by simp [b, pow_two, Matrix.mul_assoc]
    _ = (((b * bᵀ) * b) * bᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (T^2).trace := by simp [T, pow_two, Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.trace, diag_apply, hdiag, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← sum_div, Energia]
      congr 1
      field_simp

private theorem energia_fila_le (hσ : EsLatino σ) (h : m < n) (i : Fin n) :
    ∑ j, ((Codigo σ i j : ℝ) - (m : ℝ)^2/n)^2 ≤ (m : ℝ)^3 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : ∑ j, (Codigo σ i j : ℝ) = (m : ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast suma_codigo_total hσ i
  have hsq : ∑ j, (Codigo σ i j : ℝ)^2 ≤ (m : ℝ)^3 := calc
    _ ≤ ∑ j, (m : ℝ) * (Codigo σ i j : ℝ) := by
      apply sum_le_sum
      intro j _
      have hj : Codigo σ i j ≤ m :=
        (card_le_card (inter_subset_left : Simbolos σ i ∩ Simbolos σ j ⊆ _)).trans_eq
          (card_simbolos hσ i)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum, hs]; ring
  have hvar : ∑ j, ((Codigo σ i j : ℝ) - (m : ℝ)^2/n)^2 =
      ∑ j, (Codigo σ i j : ℝ)^2 - (m : ℝ)^4/n := by
    have hterm (j : Fin n) : ((Codigo σ i j : ℝ) - (m : ℝ)^2/n)^2 =
        (Codigo σ i j : ℝ)^2 - (2 * ((m : ℝ)^2/n)) * (Codigo σ i j : ℝ) +
          ((m : ℝ)^2/n)^2 := by ring
    simp_rw [hterm]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hvar]
  exact (sub_le_self _ (by positivity)).trans hsq

noncomputable def CotaDiagonal (m n : ℕ) : ℝ :=
  Razon m n ^ 2 / (n : ℝ)^2 + 2 * Razon m n ^ 3 / ((1-(m:ℝ)/n)*n)

private theorem gram_cuadrado_diag_le (hσ : EsLatino σ) (h : m < n) (i : Fin n) :
    ((Centrada σ * (Centrada σ)ᵀ)^2) i i ≤ CotaDiagonal m n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : 0 < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast h)
  have ht : (1-(m:ℝ)/n)*n = (n:ℝ)-m := by field_simp
  let T := Centrada σ * (Centrada σ)ᵀ
  have symmT : Tᵀ = T := by simp [T]
  have he : (T^2) i i = (∑ j, ((Codigo σ i j : ℝ) - (m : ℝ)^2/n)^2) / ((n : ℝ)-m)^4 := by
    rw [pow_two, Matrix.mul_apply, sum_div]
    apply sum_congr rfl
    intro j _
    have hs : T j i = T i j := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N i j) symmT
    rw [hs, ← pow_two, show T i j = _ from gram_codigo hσ h i j, div_pow, ← pow_mul]
  change (T^2) i i ≤ _
  rw [he]
  calc
    _ ≤ (m : ℝ)^3 / ((n : ℝ)-m)^4 := by
      exact div_le_div_of_nonneg_right (energia_fila_le hσ h i) (by positivity)
    _ = Razon m n ^ 3 / ((n : ℝ)-m) := by
      rw [Razon, div_pow, div_div, ← pow_succ]
    _ ≤ CotaDiagonal m n := by
      rw [CotaDiagonal, ht, mul_div_assoc]
      have hR : 0 ≤ Razon m n := div_nonneg (Nat.cast_nonneg _) hd.le
      linarith [show 0 ≤ Razon m n^2 / (n:ℝ)^2 by positivity,
        show 0 ≤ Razon m n^3 / ((n:ℝ)-m) by positivity]

private theorem latino_inversas (hσ : EsLatino σ) : EsLatino (fun r => (σ r).symm) := by
  intro r t hrt j he
  change (σ r).symm j = (σ t).symm j at he
  apply hσ r t hrt ((σ r).symm j)
  rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]

private theorem centrada_inversas (h : m < n) :
    Centrada (fun r => (σ r).symm) = (Centrada σ)ᵀ := by
  ext i j
  simp only [transpose_apply, centrada_entrada h]
  have he : j ∈ Simbolos (fun r => (σ r).symm) i ↔ i ∈ Simbolos σ j := by
    simp only [Simbolos, mem_image, mem_univ, true_and]
    exact exists_congr fun r => (σ r).symm_apply_eq.trans eq_comm
  simp [he]

/-- Ambas cotas diagonales del lema 3.1(f) [identidades.tex:31–32,51–54]. -/
theorem diagonales_gram_cuadrado (hσ : EsLatino σ) (h : m < n) (i : Fin n) :
    (((Centrada σ)ᵀ * Centrada σ)^2) i i ≤ CotaDiagonal m n ∧
      ((Centrada σ * (Centrada σ)ᵀ)^2) i i ≤ CotaDiagonal m n := by
  refine ⟨?_, gram_cuadrado_diag_le hσ h i⟩
  simpa only [centrada_inversas h, transpose_transpose] using
    gram_cuadrado_diag_le (latino_inversas hσ) h i

end Erdos725.Articulo1
