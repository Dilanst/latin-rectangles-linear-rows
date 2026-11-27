import Erdos725Articulo1.BregmanOrden
import Erdos725Articulo1.BregmanPesos

open Finset

namespace Erdos725.Articulo1

namespace BregmanFinito

variable {n : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M]

private def duenos (σ : Equiv.Perm (Fin n)) (i : Fin n) := univ.filter fun j => M i (σ j)

private theorem card_duenos (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (duenos M σ i).card = (univ.filter (M i)).card := by
  apply card_bij (fun j _ => σ j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  · intro _ _ _ _ h
    exact σ.injective h
  · intro b hb
    exact ⟨σ.symm b, mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hb).2⟩,σ.apply_symm_apply b⟩

private theorem opciones_eq_rango (ρ σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (opciones M ρ σ i).card = rango (duenos M σ i) ρ i := by
  symm
  unfold rango
  apply card_bij (fun j _ => σ j)
  · intro j hj
    obtain ⟨hM,hρ⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hM).2,?_⟩
    intro a ha heq
    rw [σ.injective heq] at ha
    exact ha.not_ge hρ
  · intro _ _ _ _ h
    exact σ.injective h
  · intro b hb
    obtain ⟨hM,hρ⟩ := (mem_filter.mp hb).2
    refine ⟨σ.symm b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using hM⟩,?_⟩,σ.apply_symm_apply b⟩
    exact le_of_not_gt (fun h => hρ _ h (σ.apply_symm_apply b))

private theorem media_log_opciones {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Emparejamientos M) (i : Fin n) :
    (∑ ρ : Equiv.Perm (Fin n), Real.log ((opciones M ρ σ i).card : ℝ)) =
      Fintype.card (Equiv.Perm (Fin n)) *
        (Real.log ((univ.filter (M i)).card.factorial : ℝ) / (univ.filter (M i)).card) := by
  have hi : i ∈ duenos M σ i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hσ).2 i⟩
  simp only [opciones_eq_rango, suma_ordenes_log_rango _ hi, card_duenos]

private theorem info_orden (ρ : Equiv.Perm (Fin n)) (hS : (Emparejamientos M).Nonempty) :
    (Emparejamientos M).card * Real.log ((Emparejamientos M).card : ℝ) ≤
      ∑ σ ∈ Emparejamientos M, ∑ i, Real.log ((opciones M ρ σ i).card : ℝ) := by
  let S := Emparejamientos M
  let s : ℝ := S.card
  let W := fun σ : Equiv.Perm (Fin n) => ∏ i, ((opciones M ρ σ i).card : ℝ)⁻¹
  have hs : 0 < s := by dsimp [s,S]; exact_mod_cast hS.card_pos
  have hcard (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ S) (i : Fin n) : 0 < ((opciones M ρ σ i).card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨_,elegido_mem M ρ hσ i⟩)
  have hpoint (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ S) : Real.log s -
      (∑ i, Real.log ((opciones M ρ σ i).card : ℝ)) ≤ s * W σ - 1 := by
    have hW : 0 < W σ := prod_pos (fun i _ => inv_pos.mpr (hcard σ hσ i))
    have h := Real.log_le_sub_one_of_pos (mul_pos hs hW)
    rw [Real.log_mul hs.ne' hW.ne'] at h
    have hlog : Real.log (W σ) = -(∑ i, Real.log ((opciones M ρ σ i).card : ℝ)) := by
      rw [show W σ = _ from rfl, Real.log_prod (fun i _ => inv_ne_zero (hcard σ hσ i).ne')]
      simp only [Real.log_inv, sum_neg_distrib]
    simpa only [hlog, sub_eq_add_neg] using h
  have hsum := sum_le_sum hpoint
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, mul_one] at hsum
  have hW := mul_le_mul_of_nonneg_left (suma_pesos M ρ) hs.le
  change s * (∑ σ ∈ S, W σ) ≤ s * 1 at hW
  change s * Real.log s - _ ≤ s * (∑ σ ∈ S, W σ) - s at hsum
  change s * Real.log s ≤ _
  linarith only [hsum,hW]

/-- Desigualdad de Brégman para una máscara dada, obtenida al promediar el orden de las filas.
Referencia: J. Radhakrishnan, *An Entropy Proof of Bregman's Theorem*, JCTA 77 (1997), 161–164. -/
theorem cota_emparejamientos : ((Emparejamientos M).card : ℝ) ≤
    ∏ i, (((univ.filter (M i)).card.factorial : ℝ) ^ (1 / ((univ.filter (M i)).card : ℝ))) := by
  have hfac (i : Fin n) : 0 < ((univ.filter (M i)).card.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hprod : 0 < ∏ i, (((univ.filter (M i)).card.factorial : ℝ) ^ (1 / ((univ.filter (M i)).card : ℝ))) :=
    prod_pos (fun i _ => Real.rpow_pos_of_pos (hfac i) _)
  rcases (Emparejamientos M).eq_empty_or_nonempty with he | he
  · simpa [he] using hprod.le
  let S := Emparejamientos M
  let s : ℝ := S.card
  let o : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let b := fun i : Fin n => Real.log ((univ.filter (M i)).card.factorial : ℝ) / (univ.filter (M i)).card
  have hs : 0 < s := by dsimp [s,S]; exact_mod_cast he.card_pos
  have ho : 0 < o := by dsimp [o]; exact_mod_cast Fintype.card_pos
  have hdouble : (∑ ρ : Equiv.Perm (Fin n), ∑ σ ∈ S, ∑ i, Real.log ((opciones M ρ σ i).card : ℝ)) =
      s * (o * ∑ i, b i) := by
    rw [sum_comm]
    calc
      _ = ∑ σ ∈ S, (o * ∑ i, b i) := by
        apply sum_congr rfl
        intro σ hσ
        rw [sum_comm, mul_sum]
        exact sum_congr rfl (fun i _ => media_log_opciones M hσ i)
      _ = _ := by simp [s]
  have hall := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun ρ _ => info_orden M ρ he)
  change (∑ _ρ : Equiv.Perm (Fin n), s * Real.log s) ≤
      (∑ ρ : Equiv.Perm (Fin n), ∑ σ ∈ S, ∑ i, Real.log ((opciones M ρ σ i).card : ℝ)) at hall
  rw [hdouble] at hall
  simp only [sum_const,card_univ,nsmul_eq_mul] at hall
  change o * (s * Real.log s) ≤ s * (o * ∑ i, b i) at hall
  have hfinal : Real.log s ≤ ∑ i, b i := by
    rw [mul_left_comm s o] at hall
    exact (le_of_mul_le_mul_left (le_of_mul_le_mul_left hall ho) hs)
  apply (Real.log_le_log_iff hs hprod).mp
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hfac i) _).ne')]
  calc
    _ ≤ _ := hfinal
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [Real.log_rpow (hfac i)]
      dsimp [b]
      ring

end BregmanFinito

/-- Teorema de Brégman en la formulación de la fase 5a. -/
theorem bregman : HipBregman := fun _ M _ => BregmanFinito.cota_emparejamientos M

end Erdos725.Articulo1
