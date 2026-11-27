import Erdos725Articulo1.ClaseFinaMenor
import Erdos725Articulo1.ConstantesInsercion

open Matrix Finset

namespace Erdos725.Articulo1

theorem precision_hijo_A20 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      PuntoTorre w p → (∀ i j,p i j≤C/(k+1:ℕ)) →
      (∀ z,γ*(∑i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1)×Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
      (∀ i j,q i j≤(109/100)*p (e.1.succAbove i) (e.2.succAbove j)) ∧
      (∀ i j,q i j≤(5*C/4)/k) ∧
      (∀ z,(88/100*γ)*(∑ i,z i^2)≤formaLineas (hessianoAjustado (q.map pesoTorre)) z) := by
  let S := tasaMenor C γ
  let E := 10*C*S+2*C^2+1
  have hS : 0≤S := (tasas_insercion_positivas hC hg).2.2.2.2.1
  have hE : 0≤E := by dsimp only [E]; positivity
  obtain ⟨K₁,H₁⟩ := estabilidad_green_marginal hC hg
  obtain ⟨K₂,H₂⟩ := perdida_clase_menor hC hg
  obtain ⟨K₃,H₃⟩ := exists_nat_ge (1+12*S+20*E/γ)
  refine ⟨K₁+K₂+K₃,?_⟩
  intro k hk w p hp hm hgap e q hq
  let N := ((k+1:ℕ):ℝ)
  have hn : 0<N := by dsimp [N]; positivity
  have hh : 1+12*S+20*E/γ≤(k:ℝ) := H₃.trans (by exact_mod_cast (show K₃≤k by omega))
  have hkn : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hk0 : 0<(k:ℝ) := by linarith only [hh,hS,div_nonneg (show 0≤20*E by positivity) hg.le]
  have hE' : 0≤20*E/γ := by positivity
  have hs : S/N≤9/100 := (div_le_iff₀ hn).mpr (by linarith)
  obtain ⟨hcl,_,_⟩ := H₁ k (by omega) w p hp hm hgap e q hq
  obtain ⟨_,hgb⟩ := H₂ k (by omega) w p hp hm hgap e q hq
  have hmass (i j) : q i j≤(109/100)*p (e.1.succAbove i) (e.2.succAbove j) := by
    have h := (abs_le.mp (hcl i j)).2
    have ht := mul_le_mul_of_nonneg_right hs (nonneg_of_mem_doublyStochastic hp.1
      (i:=e.1.succAbove i) (j:=e.2.succAbove j))
    linarith only [h,ht]
  refine ⟨hmass,?_,?_⟩
  · intro i j
    apply (hmass i j).trans
    calc
      _ ≤ (5/4)*(C/N) := mul_le_mul (by norm_num) (hm _ _) (nonneg_of_mem_doublyStochastic hp.1) (by norm_num)
      _ = (5*C/4)/N := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hk0 hkn
  · intro z
    apply le_trans _ (hgb z)
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    have h20 : 20*E≤N*γ := (div_le_iff₀ hg).mp (by linarith : 20*E/γ≤N)
    have hcost : 2*E/N≤(12/100)*γ := (div_le_iff₀ hn).mpr (by nlinarith only [h20,mul_nonneg hn.le hg.le])
    change 88/100*γ≤γ-2*E/N
    linarith

theorem lipschitz_numerico_A20 :
    2*2*(107/100:ℝ)*(7/6)*Real.exp ((107/100)/8)<6 ∧
    9<2*2*(18/10:ℝ)*(7/6)*Real.exp ((18/10)/8) := by
  have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : 0≤(107/100:ℝ)/8) (by norm_num)
  have hh := Real.add_one_le_exp ((18/10:ℝ)/8)
  constructor <;> linarith only [h,hh]

theorem umbral_deriv_peso_A20 {p : ℝ} (hp : 0<p) (hs : p<1/2) :
    derivPesoTorre p-1≤3*p ↔ 12*p^2-10*p+1≥0 := by
  have hh : 0<1-2*p := by linarith
  have h : derivPesoTorre p-1=p*(2*(1-p)/(1-2*p)^2) := by
    unfold derivPesoTorre
    field_simp [hh.ne']
    ring
  rw [h,mul_comm (3:ℝ) p,mul_le_mul_iff_right₀ hp,div_le_iff₀ (sq_pos_of_pos hh)]
  constructor <;> intro h <;> nlinarith only [h]

end Erdos725.Articulo1
