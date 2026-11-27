import Erdos725Articulo1.Norma

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- La máscara dividida por su grado [clase.tex:3–4]. -/
noncomputable def Normalizada {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := (1 / ((n : ℝ)-m)) • matriz (Residual σ)

variable {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}

theorem normalizada_entrada (i j : Fin n) :
    Normalizada σ i j = if Residual σ i j then 1 / ((n : ℝ)-m) else 0 := by
  by_cases h : Residual σ i j <;> simp [Normalizada, matriz, h]

theorem normalizada_biestocastica (hσ : EsLatino σ) (h : m < n) :
    Normalizada σ ∈ doublyStochastic ℝ (Fin n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast h)
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · rw [normalizada_entrada]
    split <;> positivity
  · have hs := centrada_fila_cero hσ h i
    change ∑ j, (Normalizada σ i j - U n i j) = 0 at hs
    simp [sum_sub_distrib, U, hn] at hs
    linarith
  · have hs := centrada_columna_cero hσ h j
    change ∑ i, (Normalizada σ i j - U n i j) = 0 at hs
    simp [sum_sub_distrib, U, hn] at hs
    linarith

theorem normalizada_cota_entrada {c : ℝ} (hc : c < 1) (hm : (m : ℝ) ≤ c*n)
    (h : m < n) (i j : Fin n) : Normalizada σ i j ≤ (1 / (1-c))/n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast h)
  rw [normalizada_entrada]
  split
  · rw [div_div]
    apply one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hc) hn)
    linarith
  · exact div_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hc.le)) hn.le

/-- Cada casilla permitida pertenece a un emparejamiento perfecto [clase.tex:3–4,18–19]. -/
theorem soporte_total_residual (hσ : EsLatino σ) (h : m < n) (i j : Fin n)
    (hij : Residual σ i j) : ∃ π ∈ Emparejamientos (Residual σ), π i = j := by
  classical
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast h)
  obtain ⟨w, hw, _, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (normalizada_biestocastica hσ h)
  have hcell (u v : Fin n) :
      ∑ π : Equiv.Perm (Fin n), (if π u = v then w π else 0) = Normalizada σ u v := by
    have hh := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N u v) he
    simpa [Matrix.sum_apply, Equiv.toPEquiv_apply, mul_ite, eq_comm] using hh
  have hpos : 0 < ∑ π : Equiv.Perm (Fin n), (if π i = j then w π else 0) := by
    rw [hcell, normalizada_entrada, if_pos hij]
    positivity
  have hex : ∃ π : Equiv.Perm (Fin n), 0 < (if π i = j then w π else 0) := by
    by_contra! hnone
    exact (not_lt_of_ge (sum_nonpos fun π _ => hnone π)) hpos
  obtain ⟨π, hp⟩ := hex
  split at hp <;> rename_i heq
  · refine ⟨π, mem_filter.mpr ⟨mem_univ _, fun u => ?_⟩, heq⟩
    by_contra hu
    have hsum := hcell u (π u)
    rw [normalizada_entrada, if_neg hu] at hsum
    have hl := single_le_sum (f := fun τ : Equiv.Perm (Fin n) =>
      if τ u = π u then w τ else 0) (fun τ _ => by
        by_cases ht : τ u = π u <;> simp [ht, hw]) (mem_univ π)
    simp [hsum] at hl
    linarith
  · exact False.elim (lt_irrefl _ hp)

private theorem razon_le {c : ℝ} (hc : c < 1) (hm : (m : ℝ) ≤ c*n) (h : m < n) :
    Razon m n ≤ c/(1-c) := by
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast h)
  rw [Razon, div_le_div_iff₀ hd (sub_pos.mpr hc)]
  linarith

/-- Brecha uniforme para densidad inferior a un medio [clase.tex:6–8]. -/
theorem entrada_brecha_uniforme {c : ℝ} (hc : c < 1/2) (hm : (m : ℝ) ≤ c*n)
    (hσ : EsLatino σ) (h : m < n) :
    ‖Normalizada σ - U n‖ ≤ c/(1-c) ∧ c/(1-c) = 1-(1-2*c)/(1-c) ∧
      0 < (1-2*c)/(1-c) := by
  have hc1 : c < 1 := by linarith
  refine ⟨(norma_centrada_le_razon hσ h).trans (razon_le hc1 hm h), ?_, ?_⟩
  · field_simp [ne_of_gt (sub_pos.mpr hc1)]
    ring
  · exact div_pos (by linarith) (sub_pos.mpr hc1)

/-- La cuarta raíz de la traza controla la norma [clase.tex:9]. -/
theorem norma_le_raiz_traza :
    ‖Normalizada σ - U n‖ ≤ ((((Centrada σ)ᵀ * Centrada σ)^2).trace) ^ ((4:ℝ)⁻¹) := by
  have hp := norma_cuarta_le_traza (Centrada σ)
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) ((by positivity : 0 ≤ ‖Centrada σ‖^4).trans hp)
    (by norm_num : (0:ℝ)<4)).mpr
  simpa only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hp

/-- Control de la traza y de la brecha bajo la cota del codegrado [clase.tex:9–11]. -/
theorem entrada_brecha_codegrado {c : ℝ} (hc : c < 1) (hm : (m : ℝ) ≤ c*n)
    (hσ : EsLatino σ) (h : m < n) (hF : Energia σ ≤ ((1-c)^4 / 4)*(n:ℝ)^4)
    (hr : 4*c^2/(1-c)^2 ≤ n) :
    (((Centrada σ)ᵀ * Centrada σ)^2).trace ≤ 1/2 ∧
      ‖Normalizada σ - U n‖ ≤ (2:ℝ)^(-(4:ℝ)⁻¹) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast h)
  have hc1 : 0 < 1-c := sub_pos.mpr hc
  have hgr : Razon m n ^ 2 ≤ (c/(1-c))^2 := by
    apply pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hd.le) (razon_le hc hm h)
  have hfirst : Razon m n ^ 2 / n ≤ 1/4 := by
    rw [div_le_iff₀ hn]
    rw [div_pow] at hgr
    rw [mul_div_assoc] at hr
    linarith
  have hsecond : Energia σ / ((n:ℝ)-m)^4 ≤ 1/4 := by
    rw [div_le_iff₀ (pow_pos hd _)]
    have hs : ((1-c)*(n:ℝ))^4 ≤ ((n:ℝ)-m)^4 :=
      pow_le_pow_left₀ (mul_nonneg hc1.le hn.le) (by linarith) 4
    rw [mul_pow] at hs
    linarith
  have he : (((Centrada σ)ᵀ * Centrada σ)^2).trace ≤ 1/2 := by
    rw [traza_gram_cuadrado hσ h]
    linarith
  refine ⟨he, ?_⟩
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), ← Real.inv_rpow (by norm_num : (0:ℝ)≤2)]
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by norm_num) (by norm_num : (0:ℝ)<4)).mpr
  norm_cast
  exact (norma_cuarta_le_traza (Centrada σ)).trans (by simpa using he)

theorem brecha_codegrado_numerica : (159:ℝ)/1000 < 1 - (2:ℝ)^(-(4:ℝ)⁻¹) := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), ← Real.inv_rpow (by norm_num : (0:ℝ)≤2)]
  have hh : ((2:ℝ)⁻¹)^((4:ℝ)⁻¹) < 841/1000 := by
    apply (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num : (0:ℝ)<4)).mpr
    norm_num
  linarith

end Erdos725.Articulo1
