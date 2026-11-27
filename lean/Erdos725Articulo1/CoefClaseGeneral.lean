import Erdos725Articulo1.PropagadorMenor
import Erdos725Articulo1.CoefResidual

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

theorem entrada_nucleo_real {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (hu : ∀ i j, D i j≤M/n) (hg : γ≤1) (hgap : ‖D-U n‖≤1-γ) (i j : Fin n ⊕ Fin n) :
    let B := Propagador.simetrico D
    |(B*(1+B)⁻¹) i j| ≤ (12*M/γ)/n := by
  let B := Propagador.simetrico D
  let V := (1+B)⁻¹
  have hLV := (datos_inversa_propagador hn hD hM hγ hu hg hgap).1
  let F : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →+* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hC : (1+F B)*F V=1 := by rw [← map_one F,← map_add,← map_mul,show (1+B)*V=1 from hLV,map_one]
  have him : (1+F B)⁻¹=F V := Matrix.inv_eq_right_inv hC
  have hradio : ‖(1:ℂ)‖ ≤ Propagador.radio γ := by rw [norm_one]; unfold Propagador.radio; nlinarith [sq_nonneg γ]
  have hh := (Propagador.nucleo_complejo hn hD hM hγ hu hg hgap hradio i j).2.2
  simp only [one_smul] at hh
  change ‖(F B*(1+F B)⁻¹) i j‖ ≤ _ at hh
  rw [him,← map_mul] at hh
  change ‖((B*V) i j : ℂ)‖ ≤ _ at hh
  simp only [Complex.norm_real,Real.norm_eq_abs] at hh
  exact (hh.trans (Propagador.mayorante_entrada hn hD hM hγ hu hg hgap i j).2).trans_eq (by ring)

/-- Cota uniforme del coeficiente estático en la clase biestocástica, incluidos los menores
no regulares [base.tex:9–20; ap_formas.tex:27–31]. -/
theorem coeficiente_estatico_acotado {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (hu : ∀ i j, D i j≤M/n) (hg : γ≤1) (hgap : ‖D-U n‖≤1-γ) :
    let C := 12*M/γ
    |fe D| ≤ 4*C^3+4*C^2+C := by
  let C := 12*M/γ
  let b := D-U n
  let B := bᵀ*b
  let G := (1-B)⁻¹
  let S := Propagador.simetrico D
  let T := S*(1+S)⁻¹
  let t := C/(n:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hC : 0≤C := by dsimp [C]; positivity [show 0≤M by linarith]
  have ht : 0≤t := div_nonneg hC hn0.le
  have hT (i j) : |T i j|≤t := entrada_nucleo_real hn hD hM hγ hu hg hgap i j
  have hr : ‖b‖<1 := hgap.trans_lt (by linarith)
  have hK : T=CoefResidual.K b := CoefResidual.forma_bloques b hr
  have hP (i j : Fin n) : |(B*G) i j| ≤ t := by
    have hh := hT (.inr i) (.inr j)
    rw [hK] at hh
    simpa only [CoefResidual.K,fromBlocks_apply₂₂,Matrix.neg_apply,abs_neg] using hh
  have htrace : |(B*G).trace|≤C := calc
    _ ≤ ∑ i, |(B*G) i i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, t := sum_le_sum fun i _ => hP i i
    _ = _ := by simp [t]; field_simp
  have hcomm : B*G = G*B := by
    have hh := Matrix.mul_nonsing_inv (1-B) (isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos b hr).ne')
    have hh' := Matrix.nonsing_inv_mul (1-B) (isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos b hr).ne')
    change (1-B)*G=1 at hh
    change G*(1-B)=1 at hh'
    rw [sub_mul,one_mul] at hh
    rw [mul_sub,mul_one] at hh'
    exact sub_right_inj.mp (hh.trans hh'.symm)
  have hid : B^2*G^2=(B*G)*(B*G) := by rw [sq,sq]; calc
    B*B*(G*G)=B*(B*G)*G := by simp [Matrix.mul_assoc]
    _ = B*(G*B)*G := by rw [hcomm]
    _ = _ := by simp [Matrix.mul_assoc]
  have h2 : |(B^2*G^2).trace|≤C^2 := by
    rw [hid]
    change |∑ i, ∑ j, (B*G) i j*(B*G) j i|≤_
    calc
      _ ≤ ∑ i, ∑ j, |(B*G) i j*(B*G) j i| := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, t*t := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (hP _ _) (hP _ _) (abs_nonneg _) ht
      _ = _ := by simp [t]; field_simp
  have hsum : ∑ i, T i i^2 ≤ (2*n)*t^2 := calc
    _ ≤ ∑ _i : Fin n ⊕ Fin n, t^2 := sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hT i i) 2
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,nsmul_eq_mul]; ring
  have htrip (i j : Fin n ⊕ Fin n) : |T i i*T i j*T j j/2+T i j^3/3|≤t^3 := by
    apply (abs_add_le _ _).trans
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    have h3 := mul_le_mul (mul_le_mul (hT i i) (hT i j) (abs_nonneg _) ht) (hT j j)
      (abs_nonneg _) (mul_nonneg ht ht)
    nlinarith only [h3,pow_le_pow_left₀ (abs_nonneg _) (hT i j) 3,pow_nonneg ht 3]
  let val (i j : Fin n ⊕ Fin n) := T i i*T i j*T j j/2+T i j^3/3
  have hsum3 : |∑ i, ∑ j, val i j|≤(2*n)^2*t^3 := calc
    _ ≤ ∑ i, ∑ j, |val i j| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n ⊕ Fin n, ∑ _j : Fin n ⊕ Fin n, t^3 := sum_le_sum fun i _ => sum_le_sum fun j _ => htrip i j
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,nsmul_eq_mul]; ring
  have hquad : 0≤∑ i, T i i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hbound : |fe D| ≤ n*((3/4)*(2*n)*t^2+(2*n)^2*t^3)+(C+2*C^2+C^2)/2 := by
    change |(n:ℝ)*(-(3/4)*(∑ i, T i i^2)+∑ i, ∑ j, val i j)+
      ((B*G).trace+2*(B^2*G^2).trace+(B*G).trace^2)/2|≤_
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg hn0.le]
      apply mul_le_mul_of_nonneg_left _ hn0.le
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤3/4),abs_of_nonneg hquad,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num)) hsum3
    · rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        exact add_le_add htrace (mul_le_mul_of_nonneg_left h2 (by norm_num))
      · simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) htrace 2
  apply hbound.trans
  change (n:ℝ)*((3/4)*(2*n)*t^2+(2*n)^2*t^3)+(C+2*C^2+C^2)/2 ≤ 4*C^3+4*C^2+C
  dsimp only [t]
  field_simp
  nlinarith only [sq_nonneg C, hC, mul_nonneg (sq_nonneg C) (pow_nonneg hn0.le 2),
    mul_nonneg hC (pow_nonneg hn0.le 2)]

/-- Versión de orden uno de (L*) para la clase completa. -/
theorem error_estatico_clase (hL : HipLestrella) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, N≤n → ∀ D : Matrix (Fin n) (Fin n) ℝ,
      D ∈ doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) → ‖D-U n‖≤1-γ → |calE D|≤C/n := by
  obtain ⟨N,E,hE⟩ := hL M γ hM hγ hg
  let A := 12*M/γ
  let F := 4*A^3+4*A^2+A
  have hA : 0≤A := by dsimp [A]; positivity [show 0≤M by linarith]
  have hF : 0≤F := by dsimp [F]; positivity
  refine ⟨max N 1,F+|E|,by positivity,?_⟩
  intro n hn D hD hu hgap
  have hn1 : 1≤n := (le_max_right _ _).trans hn
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hnR
  have hh := hE n ((le_max_left _ _).trans hn) D hD hu hgap
  have hf := coeficiente_estatico_acotado hn1 hD hM hγ hu hg hgap
  have hsize : E/(n:ℝ)^2 ≤ |E|/n :=
    (div_le_div_of_nonneg_right (le_abs_self E) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hn0 (by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hnR)]))
  have htri := abs_add_le (calE D-fe D/n) (fe D/n)
  rw [sub_add_cancel,abs_div,abs_of_pos hn0] at htri
  rw [add_div]
  linarith [hh.trans hsize,div_le_div_of_nonneg_right (show |fe D|≤F from hf) hn0.le]

end Erdos725.Articulo1

