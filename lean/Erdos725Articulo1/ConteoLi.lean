import Erdos725Articulo1.MediaCodigo

open Finset

namespace Erdos725.Articulo1

/-- Columnas que pueden producir un salto del codegrado del par (i,j) [li.tex:44-55]. -/
def ColAux {n : ℕ} (i j : Fin n) : Finset (Fin n) := (univ.erase i).erase j

def OrigenEn {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) (i j h : Fin n) : Finset (Fin n) :=
  (Simbolos σ i ∩ Simbolos σ j).filter (fun s => s ∉ Simbolos σ h)

def FinEn {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) (i j h : Fin n) : Finset (Fin n) :=
  (Simbolos σ j \ Simbolos σ i).filter (fun s => s ∈ Simbolos σ h)

theorem suma_origenes_en {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (i j : Fin n) : ∑ h ∈ ColAux i j, (OrigenEn σ i j h).card = Codigo σ i j * (n-m) := by
  unfold OrigenEn Codigo
  simp only [card_filter]
  rw [sum_comm]
  have inner (s : Fin n) (hs : s ∈ Simbolos σ i ∩ Simbolos σ j) :
      ∑ h ∈ ColAux i j, (if s ∉ Simbolos σ h then 1 else 0 : ℕ) = n-m := by
    rw [← card_filter]
    have he : (ColAux i j).filter (fun h => s ∉ Simbolos σ h) = univ \ univ.filter (fun h => s ∈ Simbolos σ h) := by
      ext h
      simp only [ColAux, mem_filter, mem_erase, mem_univ, and_true, mem_sdiff, true_and]
      constructor
      · exact fun H => H.2
      · intro hn
        exact ⟨⟨fun e => hn (e ▸ (mem_inter.mp hs).2), fun e => hn (e ▸ (mem_inter.mp hs).1)⟩, hn⟩
    rw [he, card_sdiff_of_subset (subset_univ _), card_columnas_simbolo hσ]
    simp
  rw [sum_congr rfl inner]
  simp

theorem suma_fines_en {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hσ : EsLatino σ)
    (i j : Fin n) : ∑ h ∈ ColAux i j, (FinEn σ i j h).card = (m-Codigo σ i j)*(m-1) := by
  unfold FinEn
  simp only [card_filter]
  rw [sum_comm]
  have inner (s : Fin n) (hs : s ∈ Simbolos σ j \ Simbolos σ i) :
      ∑ h ∈ ColAux i j, (if s ∈ Simbolos σ h then 1 else 0 : ℕ) = m-1 := by
    rw [← card_filter]
    have he : (ColAux i j).filter (fun h => s ∈ Simbolos σ h) = (univ.filter (fun h => s ∈ Simbolos σ h)).erase j := by
      ext h
      simp only [ColAux, mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨⟨hj,_⟩,hb⟩
        exact ⟨hj,hb⟩
      · rintro ⟨hj, hb⟩
        exact ⟨⟨hj, fun e => (mem_sdiff.mp hs).2 (e ▸ hb)⟩, hb⟩
    have hj : j ∈ univ.filter (fun h => s ∈ Simbolos σ h) := mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hs).1⟩
    rw [he, card_erase_of_mem hj, card_columnas_simbolo hσ]
  rw [sum_congr rfl inner]
  have diff := card_sdiff_add_card_inter (Simbolos σ j) (Simbolos σ i)
  rw [card_simbolos hσ, inter_comm] at diff
  have he : (Simbolos σ j \ Simbolos σ i).card = m - Codigo σ i j := by unfold Codigo; omega
  simp [he]

end Erdos725.Articulo1
