import Erdos725Articulo1.Extension

open Finset

namespace Erdos725.Articulo1

/-- Símbolos ocupados en la columna i [identidades.tex:8]. -/
def Simbolos {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.image (fun r => σ r i)

/-- Codegrado de dos columnas [identidades.tex:12-13]. -/
def Codigo {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  ((Simbolos σ i) ∩ (Simbolos σ j)).card

theorem card_simbolos {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (i : Fin n) :
    (Simbolos σ i).card = m := by
  have h : Function.Injective (fun r => σ r i) := by
    intro r s he
    by_contra hne
    exact hσ r s hne i he
  simp [Simbolos, card_image_of_injective _ h]

theorem card_columnas_simbolo {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (s : Fin n) :
    (univ.filter (fun j => s ∈ Simbolos σ j)).card = m := by
  have he : univ.filter (fun j => s ∈ Simbolos σ j) = univ.image (fun r => (σ r).symm s) := by
    ext j
    simp only [Simbolos, mem_filter, mem_univ, true_and, mem_image]
    exact exists_congr fun r => (σ r).eq_symm_apply.symm.trans (eq_comm)
  have h : Function.Injective (fun r => (σ r).symm s) := by
    intro r t he
    change (σ r).symm s = (σ t).symm s at he
    by_contra hne
    apply hσ r t hne ((σ r).symm s)
    calc
      _ = s := (σ r).apply_symm_apply s
      _ = σ t ((σ r).symm s) := by rw [he, Equiv.apply_symm_apply]
  rw [he, card_image_of_injective _ h]
  simp

theorem suma_codigo_total {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (i : Fin n) :
    ∑ j, Codigo σ i j = m * m := by
  have hf (j : Fin n) : Codigo σ i j = ∑ s ∈ Simbolos σ i, if s ∈ Simbolos σ j then 1 else 0 := by
    simp only [Codigo, ← Finset.card_filter]
    congr 1
  calc
    ∑ j, Codigo σ i j = ∑ j, ∑ s ∈ Simbolos σ i, if s ∈ Simbolos σ j then 1 else 0 := by simp_rw [hf]
    _ = ∑ _s ∈ Simbolos σ i, m := by
      rw [sum_comm]
      exact sum_congr rfl fun s _ => by rw [← card_filter, card_columnas_simbolo hσ]
    _ = _ := by simp [card_simbolos hσ]

/-- Lema 3.1(f), identidad exacta de codegrados [identidades.tex:31-32]. -/
theorem suma_codigo_otros {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (i : Fin n) :
    ∑ j ∈ univ.erase i, Codigo σ i j = m * (m-1) := by
  have hd : Codigo σ i i = m := by simp [Codigo, card_simbolos hσ]
  have hs := sum_erase_add (univ : Finset (Fin n)) (fun j => Codigo σ i j) (mem_univ i)
  dsimp only at hs
  rw [hd, suma_codigo_total hσ] at hs
  cases m with
  | zero => simpa using hs
  | succ m => simpa [Nat.mul_succ] using hs

/-- Número de posibles orígenes en las columnas distintas de i [li.tex:36-38]. -/
theorem suma_origenes {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ) (i : Fin n)
    (hm : m ≤ n) : ∑ j ∈ univ.erase i, (Simbolos σ i \ Simbolos σ j).card = m * (n-m) := by
  have split (j : Fin n) : (Simbolos σ i \ Simbolos σ j).card + Codigo σ i j = m := by
    simp [Codigo, card_sdiff_add_card_inter, card_simbolos hσ]
  have hsum := calc
    (∑ j ∈ univ.erase i, (Simbolos σ i \ Simbolos σ j).card) + ∑ j ∈ univ.erase i, Codigo σ i j =
        ∑ j ∈ univ.erase i, ((Simbolos σ i \ Simbolos σ j).card + Codigo σ i j) := (sum_add_distrib).symm
    _ = (n-1)*m := by simp [split, card_erase_of_mem]
  rw [suma_codigo_otros hσ] at hsum
  cases m with
  | zero => simpa using hsum
  | succ t =>
    have hh : n - 1 = n - (t+1) + t := by omega
    have he : (n-1)*(t+1) = (t+1)*(n-(t+1)) + (t+1)*t := by rw [hh]; ring
    rw [he] at hsum
    simpa using hsum

end Erdos725.Articulo1
