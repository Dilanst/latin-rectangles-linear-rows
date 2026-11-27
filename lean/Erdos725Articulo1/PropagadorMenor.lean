import Erdos725Articulo1.ClaseMenor
import Erdos725Articulo1.DiscoPropagador

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Comparación de las inversas al suprimir índices y perturbar los restantes
[ap_menores.tex:68–86]. La suma sobre los índices suprimidos se mantiene explícita. -/
theorem diferencia_inversa_restringida {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι ↪ κ) (L V : Matrix κ κ ℝ) (Q W : Matrix ι ι ℝ)
    (hLV : L*V=1) (hWQ : W*Q=1) {a b d C H : ℝ} (ha : 0≤a) (hd : 0≤d)
    (hL : ∀ i t, t ∉ univ.map f → |L (f i) t| ≤ a)
    (hV : ∀ j t, t ∉ univ.map f → |V t (f j)| ≤ b)
    (hQ : ∀ i j, |Q i j - L (f i) (f j)| ≤ d)
    (hC : ∀ j, ∑ l, |V (f l) (f j)| ≤ C) (hH : ∀ i, ∑ l, |W i l| ≤ H)
    (i j : ι) :
    |W i j - V (f i) (f j)| ≤ H * (((univ.map f)ᶜ.card:ℝ)*a*b+d*C) := by
  let S := univ.map f
  let T := V.submatrix f f
  let R := (1:Matrix ι ι ℝ)-Q*T
  have hR (u v : ι) : R u v =
      (∑ t ∈ Sᶜ, L (f u) t * V t (f v)) -
      ∑ l, (Q u l - L (f u) (f l))*V (f l) (f v) := by
    have hsum := sum_add_sum_compl S (fun t => L (f u) t * V t (f v))
    have hret : ∑ t ∈ S, L (f u) t * V t (f v) = ∑ l, L (f u) (f l)*V (f l) (f v) := by
      simp [S]
    have hone : (1:Matrix ι ι ℝ) u v = (1:Matrix κ κ ℝ) (f u) (f v) := by
      simp only [one_apply, f.injective.eq_iff]
    rw [hret,← Matrix.mul_apply,hLV,← hone] at hsum
    simp only [R,T,Matrix.sub_apply,Matrix.mul_apply,submatrix_apply,sub_mul,sum_sub_distrib]
    linarith
  have bound (u v : ι) : |R u v| ≤ (Sᶜ.card:ℝ)*a*b+d*C := by
    rw [hR]
    apply (abs_sub _ _).trans
    apply add_le_add
    · apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _t ∈ Sᶜ, a*b := by
          apply sum_le_sum
          intro t ht
          have ho : t ∉ univ.map f := mem_compl.mp ht
          rw [abs_mul]
          exact mul_le_mul (hL u t ho) (hV v t ho) (abs_nonneg _) ha
        _ = _ := by simp [mul_assoc]
    · apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ l, d*|V (f l) (f v)| := sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hQ u l) (abs_nonneg _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hC v) hd
  have heq : W-T=W*R := by rw [show R = 1-Q*T from rfl,mul_sub,mul_one,← mul_assoc,hWQ,one_mul]
  change |(W-T) i j| ≤ _
  rw [heq,Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l, |W i l| * ((Sᶜ.card:ℝ)*a*b+d*C) := sum_le_sum fun l _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound l j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hH i) ((abs_nonneg _).trans (bound i j))

open Propagador

/-- Inversa real en z=1, mayoración de sus entradas fuera de la diagonal y sumas absolutas.
Las cotas se deducen del desarrollo complejo de A.1. -/
theorem datos_inversa_propagador {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (hu : ∀ i j, D i j ≤ M/n) (hg : γ≤1) (hgap : ‖D-U n‖ ≤ 1-γ) :
    let B := simetrico D
    let V := (1+B)⁻¹
    (1+B)*V=1 ∧ V*(1+B)=1 ∧ B*V=1-V ∧
    (∀ i j, i≠j → |V i j| ≤ 12*M/(γ*n)) ∧
    (∀ i, ∑ j, |V i j| ≤ 1+7*Real.sqrt M/γ) ∧
    (∀ j, ∑ i, |V i j| ≤ 1+7*Real.sqrt M/γ) := by
  let B := simetrico D
  let V := (1+B)⁻¹
  haveI : NeZero n := ⟨hn.ne'⟩
  have hnorm : ‖-B‖ < 1 := by
    rw [norm_neg]
    exact (norma_bloque_simetrico _).trans_lt (hgap.trans_lt (by linarith))
  have hunit : IsUnit (1+B) := by
    simpa using (show IsUnit (1- -B) from (Units.oneSub (-B) hnorm).isUnit)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hLV : (1+B)*V=1 := Matrix.mul_nonsing_inv _ hdet
  have hVL : V*(1+B)=1 := Matrix.nonsing_inv_mul _ hdet
  have hkernel : B*V=1-V := by rw [← hLV,add_mul,one_mul]; abel
  let F : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →+* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hC : (1+F B)*F V=1 := by rw [← map_one F,← map_add,← map_mul,hLV]
  have him : (1+F B)⁻¹ = F V := Matrix.inv_eq_right_inv hC
  have hradio : ‖(1:ℂ)‖ ≤ radio γ := by rw [norm_one]; unfold radio; nlinarith [sq_nonneg γ]
  have hker (i j : Fin n ⊕ Fin n) : |(B*V) i j| ≤ mayorante D γ i j := by
    have hh := (nucleo_complejo hn hD hM hγ hu hg hgap hradio i j).2.2
    simp only [one_smul] at hh
    change ‖(F B*(1+F B)⁻¹) i j‖ ≤ _ at hh
    rw [him,← map_mul] at hh
    change ‖((B*V) i j : ℂ)‖ ≤ _ at hh
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hh
  have hrow (i : Fin n ⊕ Fin n) : ∑ j, |V i j| ≤ 1+7*Real.sqrt M/γ := by
    calc
      _ ≤ ∑ j, (|(1 : Matrix _ _ ℝ) i j|+mayorante D γ i j) := by
        apply sum_le_sum
        intro j _
        have he : V i j = (1:Matrix _ _ ℝ) i j-(B*V) i j := by rw [hkernel,Matrix.sub_apply]; ring
        rw [he]
        exact (abs_sub _ _).trans (add_le_add le_rfl (hker i j))
      _ ≤ _ := by simpa [sum_add_distrib,one_apply,apply_ite] using
                    (add_le_add_left (suma_mayorante hn hD hM hγ hu hg hgap i) 1)
  have hsym : Vᵀ=V := by
    change ((1+B)⁻¹)ᵀ = (1+B)⁻¹
    rw [Matrix.transpose_nonsing_inv,transpose_add,transpose_one,show Bᵀ=B from simetria D]
  refine ⟨hLV,hVL,hkernel,?_,hrow,?_⟩
  · intro i j hij
    have he := hker i j
    rw [hkernel, Matrix.sub_apply,one_apply,if_neg hij,zero_sub,abs_neg] at he
    exact he.trans (mayorante_entrada hn hD hM hγ hu hg hgap i j).2
  · intro j
    have he (i : Fin n ⊕ Fin n) : V i j = V j i := congrArg (fun X => X j i) hsym
    change ∑ i, |V i j| ≤ _
    simp_rw [he]
    exact hrow j

/-- Estabilidad del propagador sobre las líneas retenidas [ap_menores.tex:61–86].
La comparación directa de las dos inversas da una constante explícita. -/
theorem cambio_propagador_menor {k K r : ℕ} (hk : 0<k) (hK : K=k+r)
    {D : Matrix (Fin K) (Fin K) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ} (f g : Fin k ↪ Fin K)
    {M γ A : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) (hA : 0≤A)
    (hD : D ∈ doublyStochastic ℝ (Fin K)) (hQ : Q ∈ doublyStochastic ℝ (Fin k))
    (hu : ∀ i j, D i j ≤ M/K) (hv : ∀ i j, Q i j ≤ 2*M/k)
    (hgap : ‖D-U K‖ ≤ 1-γ) (hgap' : ‖Q-U k‖ ≤ 1-γ/2)
    (he : ∀ i j, |(Q-U k) i j-(D-U K) (f i) (g j)| ≤ A/(K:ℝ)^2)
    (i j : Fin k ⊕ Fin k) :
    let B := simetrico D
    let B' := simetrico Q
    let e := f.sumMap g
    |(B'*(1+B')⁻¹) i j - (B*(1+B)⁻¹) (e i) (e j)| ≤
      (1+14*Real.sqrt (2*M)/γ)*(24*r*M^2/γ+A*(1+7*Real.sqrt M/γ))/(K:ℝ)^2 := by
  let e := f.sumMap g
  let B := simetrico D
  let B' := simetrico Q
  let V := (1+B)⁻¹
  let W := (1+B')⁻¹
  have hKpos : 0<K := by omega
  have hKreal : 0<(K:ℝ) := by exact_mod_cast hKpos
  obtain ⟨hLV,_,hBV,hVoff,_,hVcol⟩ := datos_inversa_propagador hKpos hD hM hγ hu hg hgap
  obtain ⟨_,hWQ,hBW,_,hWrow,_⟩ := datos_inversa_propagador hk hQ
    (by linarith : 1≤2*M) (by linarith : 0<γ/2) hv (by linarith) hgap'
  have hne (u : Fin k ⊕ Fin k) {t : Fin K ⊕ Fin K} (ht : t ∉ univ.map e) : e u ≠ t := by
    rintro rfl
    exact ht (mem_map.mpr ⟨u,mem_univ _,rfl⟩)
  have h1 (u v : Fin k ⊕ Fin k) :
      (1:Matrix (Fin k ⊕ Fin k) _ ℝ) u v = (1:Matrix (Fin K ⊕ Fin K) _ ℝ) (e u) (e v) := by
    simp only [one_apply,e.injective.eq_iff]
  have hres (u v : Fin k ⊕ Fin k) : |B' u v-B (e u) (e v)| ≤ A/(K:ℝ)^2 := by
    cases u <;> cases v <;> first
      | exact he _ _
      | exact (by simpa [B,B',simetrico,e] using (div_nonneg hA (sq_nonneg (K:ℝ))))
  have hp := diferencia_inversa_restringida e (1+B) V (1+B') W hLV hWQ
    (a:=M/K) (b:=12*M/(γ*K)) (d:=A/(K:ℝ)^2) (C:=1+7*Real.sqrt M/γ)
    (H:=1+7*Real.sqrt (2*M)/(γ/2)) (div_nonneg (by linarith) hKreal.le)
    (div_nonneg hA (sq_nonneg _)) (fun u t ht => by
      rw [Matrix.add_apply,one_apply,if_neg (hne u ht),zero_add]
      exact primera_entrada hKpos hD hM hu _ _)
    (fun v t ht => hVoff t (e v) (hne v ht).symm)
    (fun u v => by rw [Matrix.add_apply,Matrix.add_apply,h1]; simpa only [add_sub_add_left_eq_sub] using hres u v)
    (fun v => by
      have hh := sum_le_univ_sum_of_nonneg (s := univ.map e) (fun u => abs_nonneg (V u (e v)))
      simpa using hh.trans (hVcol (e v)))
    hWrow i j
  have hc : (univ.map e)ᶜ.card = 2*r := by simp [card_compl,hK]; omega
  change |(B'*(1+B')⁻¹) i j - (B*(1+B)⁻¹) (e i) (e j)| ≤ _
  rw [show B'*(1+B')⁻¹=1-W from hBW,show B*(1+B)⁻¹=1-V from hBV,Matrix.sub_apply,Matrix.sub_apply,h1]
  rw [show (1:Matrix _ _ ℝ) (e i) (e j)-W i j-((1:Matrix _ _ ℝ) (e i) (e j)-V (e i) (e j)) =
    -(W i j-V (e i) (e j)) by ring,abs_neg]
  apply hp.trans_eq
  rw [hc,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

end Erdos725.Articulo1

