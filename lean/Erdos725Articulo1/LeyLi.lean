import Erdos725Articulo1.Giro
import Erdos725Articulo1.Extremos
import Erdos725Articulo1.ConteoLi
import Erdos725Articulo1.FilasFinitas

open Finset

namespace Erdos725.Articulo1

variable {m n : ℕ}

abbrev OpcionLi (R : ↥(Lat m n)) (i : Fin n) :=
  Σ h : ↥((univ : Finset (Fin n)).erase i), ↥(Simbolos R.val i \ Simbolos R.val h.val)

theorem simbolos_rango (σ : Fin m → Equiv.Perm (Fin n)) (i s : Fin n) :
    s ∈ Simbolos σ i ↔ s ∈ Set.range (colLi σ i) := by simp [Simbolos, colLi, Set.mem_range]

theorem numero_opciones (R : ↥(Lat m n)) (i : Fin n) (hm : m ≤ n) :
    Fintype.card (OpcionLi R i) = m*(n-m) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact (Finset.sum_coe_sort (univ.erase i) (fun h => (Simbolos R.val i \ Simbolos R.val h).card)).trans
    (suma_origenes (mem_filter.mp R.property).2 i hm)

def equivOpciones (i : Fin n) : (Σ R : ↥(Lat m n), OpcionLi R i) ≃ TernaLi m n i where
  toFun := fun ⟨R, h, s⟩ => ⟨(R.val, h.val, s.val), (mem_filter.mp R.property).2, ne_of_mem_erase h.property,
    (simbolos_rango _ _ _).mp (mem_sdiff.mp s.property).1, fun h' => (mem_sdiff.mp s.property).2 ((simbolos_rango _ _ _).mpr h')⟩
  invFun := fun ⟨⟨σ,h,s⟩, hσ, hi, hsi, hsh⟩ =>
    ⟨⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩⟩, ⟨h, mem_erase.mpr ⟨hi,mem_univ _⟩⟩,
      ⟨s, mem_sdiff.mpr ⟨(simbolos_rango _ _ _).mpr hsi, fun h' => hsh ((simbolos_rango _ _ _).mp h')⟩⟩⟩
  left_inv := fun _ => rfl
  right_inv := by rintro ⟨⟨σ,h,s⟩,hσ,hi,hsi,hsh⟩; rfl

noncomputable def giroOpciones (m n : ℕ) (i : Fin n) : Equiv.Perm (Σ R : ↥(Lat m n), OpcionLi R i) :=
  ((equivOpciones i).trans (equivGiroLi m n i)).trans (equivOpciones i).symm

theorem giroOpciones_involutivo (m n : ℕ) (i : Fin n) : Function.Involutive (giroOpciones m n i) := by
  intro z
  change (equivOpciones i).symm (giroTerna ((equivOpciones i)
    ((equivOpciones i).symm (giroTerna ((equivOpciones i) z))))) = z
  rw [Equiv.apply_symm_apply, giroTerna_involutivo, Equiv.symm_apply_apply]

noncomputable def pesoLi (i : Fin n) (R R' : ↥(Lat m n)) : ℝ := ParesFinitos.peso Sigma.fst (giroOpciones m n i) R R'

theorem pesoLi_simetrico (i : Fin n) (R R' : ↥(Lat m n)) : pesoLi i R R' = pesoLi i R' R :=
  ParesFinitos.simetrico _ _ (giroOpciones_involutivo m n i) R R'

theorem pesoLi_noNeg (i : Fin n) (R R' : ↥(Lat m n)) : 0 ≤ pesoLi i R R' := ParesFinitos.noNeg _ _ R R'

theorem cardinal_ternas (i : Fin n) (hm : m ≤ n) : Fintype.card (Σ R : ↥(Lat m n), OpcionLi R i) = L m n * (m*(n-m)) := by
  rw [Fintype.card_sigma]
  simp [numero_opciones _ _ hm, L]

theorem pesoLi_marginal (i : Fin n) (R : ↥(Lat m n)) (hm : 1 ≤ m) (hn : m < n) :
    ∑ R', pesoLi i R R' = 1 / (L m n : ℝ) := by
  unfold pesoLi
  rw [ParesFinitos.marginal_sigma, cardinal_ternas i hn.le, numero_opciones _ _ hn.le]
  have hd : (0 : ℝ) < (m*(n-m) : ℕ) := by exact_mod_cast Nat.mul_pos hm (Nat.sub_pos_of_lt hn)
  rw [Nat.cast_mul (L m n) (m*(n-m))]
  field_simp

theorem pesoLi_masa (i : Fin n) (hm : 1 ≤ m) (hn : m < n) :
    ∑ R : ↥(Lat m n), ∑ R', pesoLi i R R' = 1 := by
  simp_rw [pesoLi_marginal i _ hm hn]
  have hL : (0 : ℝ) < L m n := by exact_mod_cast L_pos _ _ hn.le
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (ne_of_gt hL)

end Erdos725.Articulo1
