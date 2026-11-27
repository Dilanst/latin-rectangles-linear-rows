import Erdos725Articulo1.CotasFormaTorre
import Erdos725Articulo1.DeltaExacta

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

noncomputable def cotaPhiTorre (M γ : ℝ) :=
  let A := 12*M/γ+M
  3*A^2+(16/3:ℝ)*A^3+(3/2:ℝ)*A+1/12

/-- Lema 2.1, primera afirmación [base_b.tex:4–9]. -/
theorem phiTorre_acotado {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D∈doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (hu : ∀i j, D i j≤M/n) (hgap : ‖D-U n‖≤1-γ) : |phiTorre D| ≤ cotaPhiTorre M γ := by
  let C := 12*M/γ
  let A := C+M
  let t := A/n
  let b := D-U n
  let B := CoefResidual.B b
  let H := CoefResidual.K b
  let W := b*CoefResidual.G b
  let v := -(Matrix.diag H)-Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag B)
  let j0 := (CoefResidual.Der b).trace-B.trace
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hM0 : 0≤M := by linarith
  have hC : 0≤C := by dsimp [C]; positivity
  have ha : 0≤A := add_nonneg hC hM0
  have ht : 0≤t := div_nonneg ha hn0.le
  have hg : γ≤1 := by linarith [norm_nonneg (D-U n)]
  have hbGap : ‖b‖<1 := hgap.trans_lt (by linarith)
  have hK (i j) : |H i j|≤C/n := by
    have h := entrada_nucleo_real hn hD hM hγ hu hg hgap i j
    change |(Propagador.simetrico D*(1+Propagador.simetrico D)⁻¹) i j|≤_ at h
    have hform : Propagador.simetrico D*(1+Propagador.simetrico D)⁻¹=H := CoefResidual.forma_bloques b hbGap
    rw [hform] at h
    exact h
  have hCK : C/n≤t := div_le_div_of_nonneg_right (le_add_of_nonneg_right hM0) hn0.le
  have hMK : M/n≤t := div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) hn0.le
  have hH (i j) := (hK i j).trans hCK
  have hI (i j) : |CoefResidual.Izq b i j|≤t := by
    simpa only [H,CoefResidual.K,fromBlocks_apply₁₁,Matrix.neg_apply,abs_neg] using hH (.inl i) (.inl j)
  have hJ (i j) : |CoefResidual.Der b i j|≤C/n := by
    simpa only [H,CoefResidual.K,fromBlocks_apply₂₂,Matrix.neg_apply,abs_neg] using hK (.inr i) (.inr j)
  have hW (i j) : |W i j|≤C/n := hK (.inl i) (.inr j)
  have hb (i j) : |b i j|≤M/n := by
    have hv : 0≤D i j := nonneg_of_mem_doublyStochastic hD
    have h1 := div_le_div_of_nonneg_right hM hn0.le
    change |D i j-1/(n:ℝ)|≤_
    exact abs_le.mpr ⟨by linarith,by linarith [hu i j,show 0≤1/(n:ℝ) by positivity]⟩
  have hY (i j) : |W i j-b i j|≤t := (abs_sub _ _).trans ((add_le_add (hW i j) (hb i j)).trans_eq (add_div ..).symm)
  let d := Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag B)
  have hd (i) : |d i|≤M/n := by
    have hb0 (j : Fin n ⊕ Fin n) : 0≤∑ l, (Propagador.simetrico D j l)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have he (j : Fin n ⊕ Fin n) : d j=∑ l, (Propagador.simetrico D j l)^2 := by
      cases j <;> simp [d,b,B,CoefResidual.B,Propagador.simetrico,Fintype.sum_sum_type,Matrix.mul_apply,sq]
    rw [he,abs_of_nonneg (hb0 _)]
    exact Propagador.filas_bloque hn hD hu _
  have hv (i) : |v i|≤t := by
    change |-H i i-d i|≤_
    apply (abs_sub _ _).trans
    rw [abs_neg]
    exact (add_le_add (hK _ _) (hd _)).trans_eq (add_div ..).symm
  have hj0 : |j0|≤A := by
    have hj (i : Fin n) : |CoefResidual.Der b i i-B i i|≤t :=
      (abs_sub _ _).trans ((add_le_add (hJ i i) (hd (.inr i))).trans_eq (add_div ..).symm)
    change |(∑ i, CoefResidual.Der b i i)-(∑ i, B i i)|≤_
    rw [← sum_sub_distrib]
    exact (cota_suma_uniforme _ hj).trans_eq (by simp [t]; field_simp)
  have htr : |(B^2*(CoefResidual.G b)^2).trace|≤A^2 := by
    rw [show B^2*(CoefResidual.G b)^2=CoefResidual.Der b*CoefResidual.Der b from cuadrado_resolvente_torre b hbGap]
    have h (i j : Fin n) : |CoefResidual.Der b i j*CoefResidual.Der b j i|≤t^2 := by
      rw [abs_mul,sq]; exact mul_le_mul ((hJ _ _).trans hCK) ((hJ _ _).trans hCK) (abs_nonneg _) ht
    exact (cota_suma_doble_uniforme _ h).trans_eq (by simp [t]; field_simp)
  have hq : |(n:ℝ)*terminoCuadratico H v|≤(3/2:ℝ)*A^2+2*A^3 := by
    rw [abs_mul,abs_of_pos hn0]
    apply (mul_le_mul_of_nonneg_left (cota_termino_cuadratico H v ht hH hv) hn0.le).trans_eq
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,t]
    field_simp
    ring
  have hc (f : Fin n→Fin n→ℝ) (h : ∀i j, |f i j|≤t^3) : |(n:ℝ)*sumaCeldas f|≤A^3 := by
    rw [abs_mul,abs_of_pos hn0]
    exact (mul_le_mul_of_nonneg_left (cota_suma_doble_uniforme _ h) hn0.le).trans_eq (by simp [t]; field_simp)
  have hL := hc (fun i j => CoefResidual.Izq b i j^3) (fun i j => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hI _ _) _)
  have hR := hc (fun i j => CoefResidual.Der b i j^3) (fun i j => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hJ _ _).trans hCK) _)
  have hZ := hc (fun i j => b i j*(W i j-b i j)^2) (fun i j => by
    dsimp only; rw [sq,← mul_assoc]; exact cota_tres_factores ht ((hb _ _).trans hMK) (hY _ _) (hY _ _))
  have hU := hc (fun i j => (W i j-b i j)^3) (fun i j => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY _ _) _)
  have hj2 := pow_le_pow_left₀ (abs_nonneg _) hj0 2
  rw [sq_abs] at hj2
  change |(B^2*(CoefResidual.G b)^2).trace+j0^2/2-(3/2)*j0 +
    (n:ℝ)*(terminoCuadratico H v - (sumaCeldas (fun i j => CoefResidual.Izq b i j^3)+sumaCeldas (fun i j => CoefResidual.Der b i j^3))/3+
      2*sumaCeldas (fun i j => b i j*(W i j-b i j)^2)+(2/3)*sumaCeldas (fun i j => (W i j-b i j)^3))-1/12|≤
      3*A^2+(16/3:ℝ)*A^3+(3/2:ℝ)*A+1/12
  obtain ⟨htr1,htr2⟩ := abs_le.mp htr
  obtain ⟨hj1,hj3⟩ := abs_le.mp hj0
  obtain ⟨hq1,hq2⟩ := abs_le.mp hq
  obtain ⟨hL1,hL2⟩ := abs_le.mp hL
  obtain ⟨hR1,hR2⟩ := abs_le.mp hR
  obtain ⟨hZ1,hZ2⟩ := abs_le.mp hZ
  obtain ⟨hU1,hU2⟩ := abs_le.mp hU
  apply abs_le.mpr
  constructor <;> linarith only [htr1,htr2,hj1,hj3,hj2,sq_nonneg j0,sq_nonneg A,hq1,hq2,hL1,hL2,hR1,hR2,hZ1,hZ2,hU1,hU2]

/-- La condición M≥1 ya se deduce de una fila de la matriz biestocástica. -/
theorem lema_2_1_coeficiente {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D∈doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hγ : 0<γ)
    (hu : ∀i j, D i j≤M/n) (hgap : ‖D-U n‖≤1-γ) : |phiTorre D| ≤ cotaPhiTorre M γ := by
  let i : Fin n := ⟨0,hn⟩
  have hrow := (mem_doublyStochastic_iff_sum.mp hD).2.1 i
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hM : 1≤M := calc
    1 = ∑ j, D i j := hrow.symm
    _ ≤ ∑ _j : Fin n, M/n := sum_le_sum (fun j _ => hu i j)
    _ = M := by simp; field_simp
  exact phiTorre_acotado hn hD hM hγ hu hgap

/-- Segunda afirmación del Lema 2.1, con C_T=C_φ+C_R para cualquier máscara a la que
se aplica la estimación (T) [base_b.tex:8–10]. -/
theorem errorTorre_acotado_de_T {n : ℕ} (hn : 0<n)
    {D w p : Matrix (Fin n) (Fin n) ℝ} (hD : D∈doublyStochastic ℝ (Fin n))
    {M γ CR : ℝ} (hM : 1≤M) (hγ : 0<γ) (hu : ∀i j, D i j≤M/n)
    (hgap : ‖D-U n‖≤1-γ) (hT : |errorTorre w p-phiTorre D/n|≤CR/(n:ℝ)^2) :
    |errorTorre w p|≤(cotaPhiTorre M γ+CR)/n := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hCR : 0≤CR := by
    have hx := (abs_nonneg _).trans hT
    have h := (le_div_iff₀ (sq_pos_of_pos hn0)).mp hx
    simpa only [zero_mul] using h
  calc
    _ = |(errorTorre w p-phiTorre D/n)+phiTorre D/n| := by rw [sub_add_cancel]
    _ ≤ CR/(n:ℝ)^2+cotaPhiTorre M γ/n := (abs_add_le ..).trans (add_le_add hT (by
      rw [abs_div,abs_of_pos hn0]
      exact div_le_div_of_nonneg_right (phiTorre_acotado hn hD hM hγ hu hgap) hn0.le))
    _ ≤ (cotaPhiTorre M γ+CR)/n := by
      rw [add_div]
      linarith only [div_le_div_of_nonneg_left hCR hn0 (show (n:ℝ)≤(n:ℝ)^2 by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn1)])]

end Erdos725.Articulo1
