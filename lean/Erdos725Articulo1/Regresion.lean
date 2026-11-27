import Erdos725Articulo1.LeyLi
import Erdos725Articulo1.Momentos

open Finset

namespace Erdos725.Articulo1

variable {m n : ℕ}

private def equivOrigenes (R : ↥(Lat m n)) (i h : Fin n) :
    ↥(Simbolos R.val i \ Simbolos R.val h) ≃ OrigenesLi (colLi R.val i) (colLi R.val h) where
  toFun s := ⟨s.val, (simbolos_iff_rango ..).mp (mem_sdiff.mp s.property).1,
    fun e => (mem_sdiff.mp s.property).2 ((simbolos_iff_rango ..).mpr e)⟩
  invFun s := ⟨s.val, mem_sdiff.mpr ⟨(simbolos_iff_rango ..).mpr s.property.1,
    fun e => s.property.2 ((simbolos_iff_rango ..).mp e)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def extremosOpcion (R : ↥(Lat m n)) (i h : Fin n) :
    ↥(Simbolos R.val i \ Simbolos R.val h) ≃ ↥(Simbolos R.val h \ Simbolos R.val i) :=
  let hR := (mem_filter.mp R.property).2
  ((equivOrigenes R i h).trans (equivExtremos (colLi_inyectiva hR i) (colLi_inyectiva hR h))).trans
    (equivOrigenes R h i).symm

private theorem extremosOpcion_val (R : ↥(Lat m n)) (i h : Fin n)
    (s : ↥(Simbolos R.val i \ Simbolos R.val h)) :
    (extremosOpcion R i h s).val = extremoLi (mem_filter.mp R.property).2 i h ((equivOrigenes R i h) s).property.2 := by
  let hR := (mem_filter.mp R.property).2
  let s' := equivOrigenes R i h s
  exact extremoLi_unico hR s'.property.2
    (destino_mem (colLi_inyectiva hR i) (colLi_inyectiva hR h) s')
    (destinoLi (colLi_inyectiva hR i) (colLi_inyectiva hR h) s').property.2

noncomputable def indFinLi (R : ↥(Lat m n)) (i j : Fin n) (z : OpcionLi R i) : ℝ :=
  if z.1.val = j then 0 else if (extremosOpcion R i z.1.val z.2).val ∈ Simbolos R.val j then 1 else 0

def indOrigenLi (R : ↥(Lat m n)) (i j : Fin n) (z : OpcionLi R i) : ℝ :=
  if z.1.val = j then 0 else if z.2.val ∈ Simbolos R.val j then 1 else 0

private theorem contar_indicador (A B : Finset (Fin n)) :
    (∑ v : ↥A, if v.val ∈ B then (1 : ℝ) else 0) = ((A.filter (· ∈ B)).card : ℝ) := by
  rw [Finset.sum_coe_sort A (fun x => if x ∈ B then (1 : ℝ) else 0), Finset.card_filter]
  push_cast
  rfl

private theorem suma_excluir (i j : Fin n) (f : Fin n → ℝ) :
    (∑ h : ↥((univ : Finset (Fin n)).erase i), if h.val = j then 0 else f h.val) =
    ∑ h ∈ ColAux i j, f h := by
  rw [Finset.sum_coe_sort (univ.erase i) (fun x => if x = j then 0 else f x)]
  have he : ColAux i j = (univ.erase i).filter (fun h => h ≠ j) := by
    ext h; simp [ColAux, and_comm]
  rw [he, Finset.sum_filter]
  simp

theorem suma_indFinLi (R : ↥(Lat m n)) (i j : Fin n) :
    (∑ z, indFinLi R i j z) = (((m - Codigo R.val i j) * (m-1) : ℕ) : ℝ) := by
  classical
  rw [Fintype.sum_sigma]
  have hh (h : ↥((univ : Finset (Fin n)).erase i)) :
      (∑ s, indFinLi R i j ⟨h,s⟩) = if h.val = j then 0 else ((FinEn R.val i j h.val).card : ℝ) := by
    by_cases hj : h.val = j
    · simp [indFinLi, hj]
    · simp only [indFinLi, if_neg hj]
      rw [(extremosOpcion R i h.val).sum_comp (fun v => if v.val ∈ Simbolos R.val j then (1 : ℝ) else 0),
        contar_indicador]
      congr 2
      ext v
      simp [FinEn]
      tauto
  simp_rw [hh]
  rw [suma_excluir i j (fun h => ((FinEn R.val i j h).card : ℝ)), ← Nat.cast_sum,
    suma_fines_en (mem_filter.mp R.property).2]

theorem suma_indOrigenLi (R : ↥(Lat m n)) (i j : Fin n) :
    (∑ z, indOrigenLi R i j z) = ((Codigo R.val i j * (n-m) : ℕ) : ℝ) := by
  classical
  rw [Fintype.sum_sigma]
  have hh (h : ↥((univ : Finset (Fin n)).erase i)) :
      (∑ s, indOrigenLi R i j ⟨h,s⟩) = if h.val = j then 0 else ((OrigenEn R.val i j h.val).card : ℝ) := by
    by_cases hj : h.val = j
    · simp [indOrigenLi, hj]
    · simp only [indOrigenLi, if_neg hj]
      rw [contar_indicador]
      congr 2
      ext v
      simp [OrigenEn]
      tauto
  simp_rw [hh]
  rw [suma_excluir i j (fun h => ((OrigenEn R.val i j h).card : ℝ)), ← Nat.cast_sum,
    suma_origenes_en (mem_filter.mp R.property).2]

theorem salto_opcionLi (R : ↥(Lat m n)) (i j : Fin n) (hij : i ≠ j) (z : OpcionLi R i) :
    (Codigo ((giroOpciones m n i ⟨R,z⟩).1.val) i j : ℝ) - Codigo R.val i j =
      indFinLi R i j z - indOrigenLi R i j z := by
  obtain ⟨h,s⟩ := z
  let o := equivOrigenes R i h.val s
  have hinv (u : TernaLi m n i) : ((equivOpciones i).symm u).1.val = u.1.1 := by
    rcases u with ⟨⟨T, k, v⟩, hT, hki, hvi, hvk⟩
    rfl
  have hval : ((giroOpciones m n i ⟨R,⟨h,s⟩⟩).1.val) = giroLi R.val i h.val s.val := by
    unfold giroOpciones
    rw [Equiv.trans_apply, hinv]
    rcases R with ⟨T, hT⟩
    rcases h with ⟨k, hk⟩
    rcases s with ⟨v, hv⟩
    rfl
  rw [hval]
  have hs : s.val ∈ Set.range (colLi R.val i) := o.property.1
  have hs' : s.val ∉ Set.range (colLi R.val h.val) := o.property.2
  rw [cambio_codigo_giro (mem_filter.mp R.property).2 hs hs' hij.symm]
  by_cases hj : h.val = j <;> simp [indFinLi, indOrigenLi, hj, extremosOpcion_val]

theorem salto_pesoLi (i j : Fin n) (hij : i ≠ j) (R T : ↥(Lat m n)) (hp : 0 < pesoLi i R T) :
    |(Codigo R.val i j : ℝ) - Codigo T.val i j| ≤ 1 := by
  obtain ⟨⟨R',z⟩, hR, hT⟩ := ParesFinitos.sucesores _ _ hp
  change R' = R at hR
  subst R
  subst T
  rw [abs_sub_comm, salto_opcionLi R' i j hij z]
  unfold indFinLi indOrigenLi
  split_ifs <;> norm_num

theorem regresion_filaLi (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m < n) (R : ↥(Lat m n)) :
    (∑ T, pesoLi i R T * ((Codigo R.val i j : ℝ) - Codigo T.val i j)) =
      (∑ T, pesoLi i R T) * (((n : ℝ)-1)/(m*((n : ℝ)-m))) *
      ((Codigo R.val i j : ℝ) - m*((m : ℝ)-1)/((n : ℝ)-1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
  have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hL : (0 : ℝ) < L m n := by exact_mod_cast L_pos _ _ hmn.le
  have hcode : Codigo R.val i j ≤ m := by
    exact (Finset.card_le_card (Finset.inter_subset_left (s₁ := Simbolos R.val i)
      (s₂ := Simbolos R.val j))).trans_eq (card_simbolos (mem_filter.mp R.property).2 i)
  rw [pesoLi_marginal i R hm hmn]
  unfold pesoLi
  rw [ParesFinitos.fila_sigma, cardinal_ternas i hmn.le]
  have hh (z : OpcionLi R i) :
      (Codigo R.val i j : ℝ) - Codigo ((giroOpciones m n i ⟨R,z⟩).1.val) i j =
        indOrigenLi R i j z - indFinLi R i j z := by linarith [salto_opcionLi R i j hij z]
  simp_rw [hh]
  rw [sum_sub_distrib, suma_indFinLi, suma_indOrigenLi]
  push_cast [Nat.cast_sub hcode, Nat.cast_sub hmn.le, Nat.cast_sub hm]
  field_simp [ne_of_gt (sub_pos.mpr hn)]
  ring

/-- Proposición 4.1. Par de Li, salto acotado y regresión exacta del codegrado. -/
noncomputable def regresionLiConcreta (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m < n) :
    RegresionLi ↥(Lat m n) where
  p := pesoLi i
  noNeg := pesoLi_noNeg i
  sim := pesoLi_simetrico i
  masa := pesoLi_masa i hm hmn
  Z := fun R => Codigo R.val i j
  centro := (m : ℝ)*((m : ℝ)-1)/((n : ℝ)-1)
  tasa := ((n : ℝ)-1)/(m*((n : ℝ)-m))
  tasa_pos := by
    have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hd : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact div_pos (sub_pos.mpr hn) (mul_pos hm' hd)
  salto := salto_pesoLi i j hij
  regresion := regresion_filaLi i j hij hm hmn

end Erdos725.Articulo1
