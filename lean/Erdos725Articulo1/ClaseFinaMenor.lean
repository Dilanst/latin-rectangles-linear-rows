import Erdos725Articulo1.BrechaMenor

open Finset Matrix
namespace Erdos725.Articulo1

theorem perdida_clase_menor {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      PuntoTorre w p → (∀ i j, p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
      let N := ((k+1:ℕ):ℝ)
      let S := tasaMenor C γ
      let E := 10*C*S+2*C^2+1
      (∀ i j, q i j≤(1+S/N)*(C/N)) ∧
      (∀ z, (γ-2*E/N)*(∑ i, z i^2)≤formaLineas (hessianoAjustado (q.map pesoTorre)) z) := by
  let S := tasaMenor C γ
  let E := 10*C*S+2*C^2+1
  have hS : 0≤S := (tasas_insercion_positivas hC hg).2.2.2.2.1
  have hE : 0≤E := by dsimp [E]; positivity
  obtain ⟨k₁,hk₁⟩ := estabilidad_green_marginal hC hg
  obtain ⟨k₂,hk₂⟩ := exists_nat_ge (1+16*C+S)
  refine ⟨max k₁ k₂,?_⟩
  intro k hk w p hp hm hgap e q hq
  let N := ((k+1:ℕ):ℝ)
  let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
  have hh : 1+16*C+S≤(k:ℝ) := hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans hk)
  have hkk : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hN : 0<N := by dsimp [N]; positivity
  have hk0 : 0<(k:ℝ) := by linarith
  obtain ⟨hcl,_,_⟩ := hk₁ k ((le_max_left k₁ k₂).trans hk) w p hp hm hgap e q hq
  constructor
  · intro i j
    have h := (abs_le.mp (hcl i j)).2
    apply le_trans _ (mul_le_mul_of_nonneg_left (hm (e.1.succAbove i) (e.2.succAbove j))
      (by positivity : 0≤1+S/N))
    change q i j≤(1+S/N)*p (e.1.succAbove i) (e.2.succAbove j)
    rw [add_mul,one_mul]
    linarith only [h]
  · have hmat := hessiano_menor_entrada (by exact_mod_cast hk0) p q e hp.1 hq.1
      ((div_le_iff₀ hN).mpr (show C≤(1/16)*N by linarith)) (div_nonneg hS hN.le)
      ((div_le_one hN).mpr (by linarith)) hm hcl
    have hcard : (Fintype.card (LineaT k):ℝ)*(E/N^2)≤2*E/N := by
      simp only [LineaT,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
      rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hN) hN]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkk hE) hN.le]
    apply brecha_menor_con_perdida ((hessianoAjustado (p.map pesoTorre)).submatrix f f)
      (hessianoAjustado (q.map pesoTorre)) (by positivity : 0≤E/N^2)
      (brecha_submatriz f _ hgap) _ hcard
    intro i j
    exact (hmat i j).trans_eq (by change 10*(C/N)*(S/N)+2*(C/N)^2+1/N^2=(10*C*S+2*C^2+1)/N^2; ring)

theorem clase_hijo_cuartos {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      PuntoTorre w p → (∀ i j, p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
      (∀ i j, q i j≤(5*C/4)/k) ∧
      (∀ z, (3*γ/4)*(∑ i, z i^2)≤formaLineas (hessianoAjustado (q.map pesoTorre)) z) := by
  let S := tasaMenor C γ
  let E := 10*C*S+2*C^2+1
  have hS : 0≤S := (tasas_insercion_positivas hC hg).2.2.2.2.1
  have hE : 0≤E := by dsimp [E]; positivity
  have hEg : 0≤8*E/γ := by positivity
  obtain ⟨K₁,h₁⟩ := perdida_clase_menor hC hg
  obtain ⟨K₂,h₂⟩ := exists_nat_ge (1+4*S+8*E/γ)
  refine ⟨max K₁ K₂,?_⟩
  intro k hk w p hp hm hgap e q hq
  let N := ((k+1:ℕ):ℝ)
  have hh : 1+4*S+8*E/γ≤(k:ℝ) := h₂.trans (by exact_mod_cast (le_max_right K₁ K₂).trans hk)
  have hkk : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hn : 0<N := by dsimp [N]; positivity
  have hkpos : 0<(k:ℝ) := by linarith
  obtain ⟨hq₁,hq₂⟩ := h₁ k ((le_max_left K₁ K₂).trans hk) w p hp hm hgap e q hq
  constructor
  · intro i j
    have hs : S/N≤1/4 := (div_le_iff₀ hn).mpr (by linarith)
    apply (hq₁ i j).trans
    calc (1+S/N)*(C/N) ≤ (5/4)*(C/N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = (5*C/4)/N := by ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hkpos hkk
  · intro z
    apply le_trans _ (hq₂ z)
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => sq_nonneg (z i))
    have he : 8*E≤N*γ := (div_le_iff₀ hg).mp (by linarith : 8*E/γ≤N)
    have hs : 2*E/N≤γ/4 := (div_le_iff₀ hn).mpr (by linarith)
    change 3*γ/4≤γ-2*E/N
    linarith

end Erdos725.Articulo1
