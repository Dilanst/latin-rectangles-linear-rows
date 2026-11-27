import Erdos725Articulo1.Regresion
import Erdos725Articulo1.EnergiaLi

open Finset

namespace Erdos725.Articulo1

variable {m n : ℕ}

/-- Caminos cuyos dos extremos pertenecen a la segunda columna [li.tex:18-21]. -/
noncomputable def nuLi (R : ↥(Lat m n)) (i j : Fin n) : ℝ :=
  ∑ z, indFinLi R i j z * indOrigenLi R i j z

theorem nuLi_noNeg (R : ↥(Lat m n)) (i j : Fin n) : 0 ≤ nuLi R i j := by
  apply sum_nonneg
  intro z _
  unfold indFinLi indOrigenLi
  split_ifs <;> norm_num

theorem nuLi_es_recuento (R : ↥(Lat m n)) (i j : Fin n) : nuLi R i j =
    ((univ.filter (fun z : OpcionLi R i => z.1.val ≠ j ∧
      (extremosOpcion R i z.1.val z.2).val ∈ Simbolos R.val j ∧ z.2.val ∈ Simbolos R.val j)).card : ℝ) := by
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro z _
  unfold indFinLi indOrigenLi
  split_ifs <;> simp_all

private theorem energia_filaLi (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m < n) (R : ↥(Lat m n)) :
    (∑ y, pesoLi i R y * ((Codigo R.val i j : ℝ) - Codigo y.val i j)^2) =
      (((m : ℝ)-Codigo R.val i j)*(m-1 : ℝ) + (Codigo R.val i j : ℝ)*((n : ℝ)-m) - 2*nuLi R i j) /
        ((L m n : ℝ) * (m*((n : ℝ)-m))) := by
  unfold pesoLi
  rw [ParesFinitos.fila_sigma, cardinal_ternas i hn.le]
  have hc : Codigo R.val i j ≤ m := (card_le_card inter_subset_left).trans_eq (card_simbolos (mem_filter.mp R.property).2 i)
  have he (z : OpcionLi R i) : ((Codigo R.val i j : ℝ) - Codigo ((giroOpciones m n i ⟨R,z⟩).1.val) i j)^2 =
      indFinLi R i j z + indOrigenLi R i j z - 2*(indFinLi R i j z * indOrigenLi R i j z) := by
    rw [show ((Codigo R.val i j : ℝ) - Codigo ((giroOpciones m n i ⟨R,z⟩).1.val) i j)^2 =
      ((Codigo ((giroOpciones m n i ⟨R,z⟩).1.val) i j : ℝ) - Codigo R.val i j)^2 by ring,
      salto_opcionLi R i j hij]
    unfold indFinLi indOrigenLi
    split_ifs <;> norm_num
  simp only [he, sum_sub_distrib, sum_add_distrib, suma_indFinLi, suma_indOrigenLi, nuLi, mul_sum]
  push_cast [Nat.cast_sub hc, Nat.cast_sub hn.le, Nat.cast_sub hm]
  rfl

/-- Proposición 4.1, identidad de varianza con el número de caminos de ambos extremos [li.tex:29-33]. -/
theorem varianza_codigo_exacta (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m < n) :
    mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - m*(m-1 : ℝ)/((n : ℝ)-1))^2) =
      m*(m-1 : ℝ)*((n : ℝ)-m)/((n : ℝ)-1)^2 -
        ((∑ R : ↥(Lat m n), nuLi R i j) / L m n) / ((n : ℝ)-1) := by
  let C : ℝ := (m : ℝ)*(m-1 : ℝ)/((n : ℝ)-1)
  let lambda : ℝ := ((n : ℝ)-1)/(m*((n : ℝ)-m))
  let z (R : ↥(Lat m n)) : ℝ := Codigo R.val i j
  let N : ℝ := L m n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast L_pos m n hn.le
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast hn)
  have h1 : 0 < (n : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hmean : (∑ R, z R) = C*N := (div_eq_iff (ne_of_gt hN)).mp (media_codigo i j hij hn.le)
  have energy := energia_regresion (regresionLiConcreta i j hij hm hn)
  change (∑ x, ∑ y, pesoLi i x y * (z x - z y)^2) =
      (2*lambda) * ∑ x, (∑ y, pesoLi i x y) * (z x-C)^2 at energy
  simp_rw [pesoLi_marginal i _ hm hn] at energy
  rw [← mul_sum] at energy
  have calcRow (x : ↥(Lat m n)) : (∑ y, pesoLi i x y * (z x-z y)^2) =
      ((m*(m-1 : ℝ)) + (((n : ℝ)-m)-(m-1 : ℝ))*z x - 2*nuLi x i j)/(N*(m*((n : ℝ)-m))) := by
    rw [show (∑ y, pesoLi i x y * (z x-z y)^2) = _ from energia_filaLi i j hij hm hn x]
    dsimp [z, N]
    ring
  simp_rw [calcRow] at energy
  rw [← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_coe, nsmul_eq_mul, ← mul_sum, hmean] at energy
  rw [media_subtipo]
  change (∑ x, (z x - C)^2) / N = _ 
  change (∑ x, (z x - C)^2) / N = m*(m-1 : ℝ)*((n : ℝ)-m)/((n : ℝ)-1)^2 -
    ((∑ R, nuLi R i j) / N) / ((n : ℝ)-1)
  have hl : 0 < lambda := by dsimp [lambda]; positivity
  have hv := (eq_div_iff (by positivity : 2*lambda ≠ 0)).mpr
    ((show ((∑ x, (z x-C)^2) / N) * (2*lambda) =
        2*lambda*(1/N * ∑ x, (z x-C)^2) by ring).trans energy.symm)
  rw [hv]
  rw [← mul_sum univ (fun x => nuLi x i j) 2]
  change ((m : ℝ) * (N * (m-1 : ℝ)) + _ * (C*N) - (2 * ∑ x, nuLi x i j)) / _ / _ = _
  dsimp [lambda,C]
  field_simp [ne_of_gt hN, ne_of_gt hm', ne_of_gt hd, ne_of_gt h1]
  ring

theorem varianza_codigo_cota (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m < n) :
    mediaLat m n (fun σ => ((Codigo σ i j : ℝ) - m*(m-1 : ℝ)/((n : ℝ)-1))^2) ≤
      m*(m-1 : ℝ)*((n : ℝ)-m)/((n : ℝ)-1)^2 := by
  rw [varianza_codigo_exacta i j hij hm hn]
  have h1 : 0 < (n : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hnu : 0 ≤ ∑ R : ↥(Lat m n), nuLi R i j := sum_nonneg fun R _ => nuLi_noNeg R i j
  exact sub_le_self _ (by positivity)

end Erdos725.Articulo1
