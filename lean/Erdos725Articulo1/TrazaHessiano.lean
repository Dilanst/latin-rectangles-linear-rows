import Erdos725Articulo1.ExpansionLogdet
import Erdos725Articulo1.Incidencia

open Finset Matrix

namespace Erdos725.Articulo1

private theorem cota_traza_dos {ι : Type*} [Fintype ι] (F E : Matrix ι ι ℝ) {u v : ℝ}
    (hu : 0≤u) (hF : ∀ i j, |F i j|≤u) (hE : ∀ i, ∑ j, |E j i|≤v) :
    |(F*E).trace|≤Fintype.card ι*(u*v) := by
  calc
    _ ≤ ∑ i, |(F*E) i i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, u*v := by
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j, u*|E j i| := sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF i j) (abs_nonneg _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hE i) hu
    _ = _ := by simp

/-- Diferencia entre la traza cuadrática y las entradas diagonales del cambio de hessiano.
Los parámetros controlan el núcleo, las sumas absolutas por columna y los pesos fuera de
la diagonal, respectivamente [ap_delta.tex:57–70]. -/
theorem traza_cuadratica_hessiano {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H E : Matrix ι ι ℝ) {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hH : ∀ i j, |H i j|≤a) (hE : ∀ j, ∑ i, |E i j|≤b)
    (ho : ∀ i j, i≠j → |E i j|≤c) :
    |(((1+H)*E)^2).trace - ∑ i, (E i i)^2| ≤
      (Fintype.card ι:ℝ)^2*c^2+2*Fintype.card ι*a*b^2+(Fintype.card ι:ℝ)^2*(a*b)^2 := by
  classical
  let N : ℝ := Fintype.card ι
  let F := H*E
  have hF (i j : ι) : |F i j|≤a*b := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ t, a*|E t j| := sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hH i t) (abs_nonneg _)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hE j) ha
  have hcol (i : ι) : ∑ j, |F j i|≤N*(a*b) := by
    simpa [N] using sum_le_sum (s:=univ) (fun j _ => hF j i)
  have h1 : |(F*E).trace|≤N*(a*b)*b :=
    (cota_traza_dos F E (mul_nonneg ha hb) hF hE).trans_eq (by ring)
  have h2 : |(F*F).trace|≤N^2*(a*b)^2 :=
    (cota_traza_dos F F (mul_nonneg ha hb) hF hcol).trans_eq (by ring)
  have hdiff (i : ι) : (E*E) i i-(E i i)^2 = ∑ j ∈ univ.erase i, E i j*E j i := by
    have he := sum_erase_add (s:=univ) (fun j => E i j*E j i) (mem_univ i)
    rw [← Matrix.mul_apply] at he
    nlinarith only [he]
  have h3 : |(E*E).trace-∑ i,(E i i)^2|≤N^2*c^2 := by
    change |(∑ i,(E*E) i i)-∑ i,(E i i)^2|≤_
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : ι, N*c^2 := by
        apply sum_le_sum
        intro i _
        rw [hdiff]
        apply (abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ _j ∈ univ.erase i, c^2 := by
            apply sum_le_sum
            intro j hj
            have hji := (mem_erase.mp hj).1
            rw [abs_mul,sq]
            exact mul_le_mul (ho i j hji.symm) (ho j i hji) (abs_nonneg _) hc
          _ ≤ ∑ _j : ι, c^2 := sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => sq_nonneg _)
          _ = _ := by simp [N]
      _ = _ := by simp [N]; ring
  have heq : (((1+H)*E)^2).trace = (E*E).trace+2*(F*E).trace+(F*F).trace := by
    rw [add_mul,one_mul,pow_two,add_mul,mul_add,mul_add,trace_add,trace_add,trace_add]
    change (E*E).trace+(E*F).trace+((F*E).trace+(F*F).trace)=_
    rw [trace_mul_comm E F]; ring
  rw [heq]
  change _ ≤ N^2*c^2+2*N*a*b^2+N^2*(a*b)^2
  apply abs_le.mpr
  constructor <;> nlinarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
    (abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2]

end Erdos725.Articulo1

