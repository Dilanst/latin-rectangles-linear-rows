import Erdos725Articulo1.AplicacionesLi
import Erdos725Articulo1.Entrada

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

noncomputable def radioBueno (c : ℝ) : ℝ := (1-c)^2/2

def EsBueno {m n : ℕ} (c : ℝ) (σ : Fin m → Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → |(Codigo σ i j : ℝ)-(m:ℝ)^2/n| ≤ radioBueno c*n-2

noncomputable instance {m n : ℕ} (c : ℝ) (σ : Fin m → Equiv.Perm (Fin n)) :
    Decidable (EsBueno c σ) := Classical.propDecidable _

private theorem umbral_bueno {c N : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) (hN : 40/(1-c)^2 ≤ N) :
    40 ≤ N ∧ 20 ≤ radioBueno c*N ∧ 4*c^2/(1-c)^2 ≤ N := by
  have hc1 := sub_pos.mpr hc
  have h := (div_le_iff₀ (sq_pos_of_pos hc1)).mp hN
  have hN0 : 0 ≤ N := (div_nonneg (by norm_num) (sq_nonneg _)).trans hN
  have hs : (1-c)^2 ≤ 1 := by nlinarith [mul_nonneg hc0 hc1.le]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hs hN0]
  · unfold radioBueno
    linarith
  · exact (div_le_iff₀ (sq_pos_of_pos hc1)).mpr (by nlinarith [mul_nonneg hc0 hc1.le])

private theorem exponente_bueno {M N a : ℝ} (hN : 40 ≤ N) (ha : 0 ≤ a) (haN : 20 ≤ a*N)
    (hm : 0 < M) (hmN : M < N) :
    -(N-1)*(a*N-5/2)^2/(M*(N-M)) ≤ -2*a^2*N := by
  have ht : 3/4*a*N ≤ a*N-5/2 := by linarith
  have md : M*(N-M) ≤ N^2/4 := by nlinarith [sq_nonneg (2*M-N)]
  rw [div_le_iff₀ (mul_pos hm (sub_pos.mpr hmN))]
  have step : (2*a^2*N)*(M*(N-M)) ≤ (N-1)*(a*N-5/2)^2 := calc
    _ ≤ (2*a^2*N)*(N^2/4) := mul_le_mul_of_nonneg_left md (by positivity)
    _ ≤ (N-1)*(3/4*a*N)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ N-9 by linarith) (sq_nonneg (a*N))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (by linarith)
  linarith

private theorem cambio_centro {M N : ℝ} (hm : 0 < M) (hmN : M < N) (hn : 2 ≤ N) :
    |M*(M-1)/(N-1) - M^2/N| ≤ 1/2 := by
  have hn0 : 0 < N := by linarith
  have hn1 : 0 < N-1 := by linarith
  have hd : 0 < N-M := sub_pos.mpr hmN
  have he : M*(M-1)/(N-1) - M^2/N = -(M*(N-M)/(N*(N-1))) := by field_simp; ring
  rw [he, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (mul_pos hn0 hn1)]
  nlinarith [sq_nonneg (2*M-N), mul_nonneg hn0.le (by linarith : 0 ≤ N-2)]

/-- Unión de los sucesos para pares distintos, con la constante impresa [bueno.tex:6–9,15–22]. -/
theorem prob_no_bueno {m n : ℕ} {c : ℝ} (hc : c < 1) (hN : 40/(1-c)^2 ≤ n)
    (hm : 1 ≤ m) (hmN : (m:ℝ) ≤ c*n) :
    mediaLat m n (fun σ => if EsBueno c σ then 0 else 1) ≤
      (n:ℝ)^2 * Real.exp (-2*(radioBueno c)^2*n) := by
  classical
  have hn0 : 0 < (n:ℝ) := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hN
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left (hm0.le.trans hmN) hn0
  have hmn : (m:ℝ) < n := hmN.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hmnN : m < n := by exact_mod_cast hmn
  let a := radioBueno c
  let t := a*n-5/2
  let μ := (m:ℝ)*(m-1)/(n-1)
  let u := Real.exp (-2*a^2*n)
  have hu : 0 ≤ u := (Real.exp_pos _).le
  have ha : 0 ≤ a := by dsimp [a,radioBueno]; positivity
  obtain ⟨hn,han,_⟩ := umbral_bueno hc0 hc hN
  have htt : 0 ≤ t := by dsimp [t,a]; linarith
  let J (i j : Fin n) (σ : Fin m → Equiv.Perm (Fin n)) : ℝ :=
    if i = j then 0 else if t ≤ |(Codigo σ i j : ℝ)-μ| then 1 else 0
  have hjpos (i j : Fin n) (σ) : 0 ≤ J i j σ := by dsimp [J]; split_ifs <;> norm_num
  have hj (i j : Fin n) : mediaLat m n (J i j) ≤ 2*u := by
    by_cases hij : i=j
    · simp [J,hij,mediaLat,hu]
    · have hh := cola_codigo_uniforme i j hij hm hmnN t htt
      apply (by simpa [J,hij,μ] using hh : mediaLat m n (J i j) ≤ _).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by simpa [t] using exponente_bueno hn ha han hm0 hmn)
  have hpoint (σ : Fin m → Equiv.Perm (Fin n)) :
      2*(if EsBueno c σ then (0:ℝ) else 1) ≤ ∑ i, ∑ j, J i j σ := by
    split
    · simpa using sum_nonneg (fun i _ => sum_nonneg (fun j _ => hjpos i j σ))
    · rename_i hb
      unfold EsBueno at hb
      push_neg at hb
      obtain ⟨i,j,hij,he⟩ := hb
      have hdiff : |μ-(m:ℝ)^2/n| ≤ 1/2 := cambio_centro hm0 hmn (by linarith)
      have htri := abs_sub_le (Codigo σ i j : ℝ) μ ((m:ℝ)^2/n)
      have ht : t ≤ |(Codigo σ i j : ℝ)-μ| := by dsimp [t,a]; linarith
      have h1 : J i j σ = 1 := by simp [J,hij,ht]
      have h2 : J j i σ = 1 := by simpa [J,hij.symm,Codigo,inter_comm (Simbolos σ j)] using
        (show (if t ≤ |(Codigo σ i j : ℝ)-μ| then (1:ℝ) else 0) = 1 from if_pos ht)
      have hi := single_le_sum (fun k _ => hjpos i k σ) (mem_univ j)
      have hj' := single_le_sum (fun k _ => hjpos j k σ) (mem_univ i)
      rw [h1] at hi
      rw [h2] at hj'
      calc
        _ ≤ (∑ k, J i k σ) + ∑ k, J j k σ := by linarith
        _ = ∑ k ∈ ({i,j} : Finset (Fin n)), ∑ l, J k l σ := by simp [hij]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ =>
          sum_nonneg fun l _ => hjpos k l σ)
  have hmean : 2*mediaLat m n (fun σ => if EsBueno c σ then 0 else 1) ≤ ∑ i, ∑ j, mediaLat m n (J i j) := by
    unfold mediaLat
    simp_rw [← sum_div]
    rw [← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ σ ∈ Lat m n, ∑ i, ∑ j, J i j σ := sum_le_sum (fun σ _ => hpoint σ)
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
  have htotal : (∑ i : Fin n, ∑ j : Fin n, mediaLat m n (J i j)) ≤ (n:ℝ)^2*(2*u) := calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2*u := sum_le_sum (fun i _ => sum_le_sum (fun j _ => hj i j))
    _ = _ := by simp; ring
  change _ ≤ (n:ℝ)^2*u
  linarith

private theorem simbolos_quitar {m n : ℕ} (T : Fin (m+1) → Equiv.Perm (Fin n)) (r : Fin (m+1))
    (i : Fin n) : Simbolos T i = insert (T r i) (Simbolos (r.removeNth T) i) := by
  ext s
  simp only [Simbolos, mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨k,rfl⟩
    rcases r.eq_self_or_eq_succAbove k with h | ⟨u,hu⟩
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨u,by rw [hu]; rfl⟩
  · rintro (rfl | ⟨k,rfl⟩)
    · exact ⟨r,rfl⟩
    · exact ⟨r.succAbove k,rfl⟩

private theorem codigo_quitar {m n : ℕ} (T : Fin (m+1) → Equiv.Perm (Fin n)) (r : Fin (m+1))
    (i j : Fin n) : Codigo (r.removeNth T) i j ≤ Codigo T i j ∧
      Codigo T i j ≤ Codigo (r.removeNth T) i j + 2 := by
  let S := Simbolos (r.removeNth T)
  unfold Codigo
  rw [simbolos_quitar T r i, simbolos_quitar T r j]
  change (S i ∩ S j).card ≤ _ ∧ _ ≤ (S i ∩ S j).card + 2
  constructor
  · exact card_le_card (inter_subset_inter (subset_insert _ _) (subset_insert _ _))
  · have hsub : insert (T r i) (S i) ∩ insert (T r j) (S j) ⊆
        insert (T r i) (insert (T r j) (S i ∩ S j)) := by
      intro u hu
      simp only [mem_insert, mem_inter] at hu ⊢
      tauto
    exact (card_le_card hsub).trans (by
      have hi := card_insert_le (T r i) (insert (T r j) (S i ∩ S j))
      have hj := card_insert_le (T r j) (S i ∩ S j)
      omega)

theorem codigo_centrado_quitar {m n : ℕ} (T : Fin (m+1) → Equiv.Perm (Fin n)) (r : Fin (m+1))
    (hm : m+1 ≤ n) (i j : Fin n) :
    |((Codigo (r.removeNth T) i j : ℝ) - (m:ℝ)^2/n) -
      ((Codigo T i j : ℝ) - ((m:ℝ)+1)^2/n)| ≤ 2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmr : (m:ℝ)+1 ≤ n := by exact_mod_cast hm
  obtain ⟨hl,hu⟩ := codigo_quitar T r i j
  have hl' : (Codigo (r.removeNth T) i j : ℝ) ≤ Codigo T i j := by exact_mod_cast hl
  have hu' : (Codigo T i j : ℝ) ≤ Codigo (r.removeNth T) i j + 2 := by exact_mod_cast hu
  have he : ((m:ℝ)+1)^2/n - (m:ℝ)^2/n = (2*m+1)/n := by ring
  have hlow : 0 ≤ (2*(m:ℝ)+1)/n := by positivity
  have hhigh : (2*(m:ℝ)+1)/n ≤ 2 := (div_le_iff₀ hn).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem energia_de_radio {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} {c : ℝ}
    (hx : ∀ i j, i ≠ j → |(Codigo σ i j : ℝ)-(m:ℝ)^2/n| ≤ radioBueno c*n) :
    Energia σ ≤ ((1-c)^4 / 4)*(n:ℝ)^4 := by
  have ha : 0 ≤ radioBueno c*(n:ℝ) := by unfold radioBueno; positivity
  calc
    _ ≤ ∑ i : Fin n, ∑ _j : Fin n, (radioBueno c*(n:ℝ))^2 := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _j ∈ univ.erase i, (radioBueno c*(n:ℝ))^2 := by
          apply sum_le_sum
          intro j hj
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).mpr (hx i j (ne_of_mem_erase hj).symm)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by simp [radioBueno]; ring

def EnClaseBuena {m n : ℕ} (c : ℝ) (σ : Fin m → Equiv.Perm (Fin n)) : Prop :=
  (∀ i j, Normalizada σ i j ≤ (1/(1-c))/n) ∧
  ‖Normalizada σ-U n‖ ≤ (2:ℝ)^(-(4:ℝ)⁻¹) ∧ (((Centrada σ)ᵀ*Centrada σ)^2).trace ≤ 1/2

private theorem clase_de_radio {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} {c : ℝ}
    (hc : c < 1) (hN : 40/(1-c)^2 ≤ n) (hmN : (m:ℝ) ≤ c*n) (hσ : EsLatino σ)
    (hx : ∀ i j, i ≠ j → |(Codigo σ i j : ℝ)-(m:ℝ)^2/n| ≤ radioBueno c*n) :
    EnClaseBuena c σ := by
  have hn0 : 0 < (n:ℝ) := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hN
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg m).trans hmN) hn0
  have hmn : (m:ℝ) < n := hmN.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have h : m < n := by exact_mod_cast hmn
  have hb := entrada_brecha_codegrado hc hmN hσ h (energia_de_radio hx) (umbral_bueno hc0 hc hN).2.2
  exact ⟨normalizada_cota_entrada hc hmN h, hb.2, hb.1⟩

/-- Apartado 5.1(b), para el rectángulo completo [bueno.tex:9–11]. -/
theorem clase_de_bueno {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} {c : ℝ}
    (hc : c < 1) (hN : 40/(1-c)^2 ≤ n) (hmN : (m:ℝ) ≤ c*n) (hσ : EsLatino σ)
    (hb : EsBueno c σ) : EnClaseBuena c σ :=
  clase_de_radio hc hN hmN hσ (fun i j hij => (hb i j hij).trans (by linarith))

/-- Apartado 5.1(b), simultáneo para toda fila que se retire [bueno.tex:23–26]. -/
theorem clase_buena_quitar_fila {m n : ℕ} {T : Fin (m+1) → Equiv.Perm (Fin n)} {c : ℝ}
    (hc : c < 1) (hN : 40/(1-c)^2 ≤ n) (hmN : ((m:ℝ)+1) ≤ c*n) (hT : EsLatino T)
    (hb : EsBueno c T) (r : Fin (m+1)) : EnClaseBuena c (r.removeNth T) := by
  have hn0 : 0 < (n:ℝ) := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hN
  have hmn : (m:ℝ)+1 ≤ n := hmN.trans (by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hm : m+1 ≤ n := by exact_mod_cast hmn
  apply clase_de_radio hc hN (by linarith) ((latino_iff_borrar_fila r T).mp hT).1
  intro i j hij
  have hdelta := codigo_centrado_quitar T r hm i j
  have hprev := hb i j hij
  push_cast at hprev
  have ht := abs_add_le (((Codigo (r.removeNth T) i j : ℝ)-(m:ℝ)^2/n) -
    ((Codigo T i j : ℝ)-((m:ℝ)+1)^2/n)) ((Codigo T i j : ℝ)-((m:ℝ)+1)^2/n)
  rw [sub_add_cancel] at ht
  linarith

end Erdos725.Articulo1
