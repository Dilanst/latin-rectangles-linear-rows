import Erdos725Articulo1.HijoGreen
import Erdos725Articulo1.PerturbacionHessiano

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

theorem brecha_submatriz {ι η : Type*} [Fintype ι] [Fintype η]
    (f : ι ↪ η) (A : Matrix η η ℝ) {g : ℝ}
    (h : ∀ x, g*(∑ i, x i^2)≤formaLineas A x) (z : ι→ℝ) :
    g*(∑ i, z i^2)≤formaLineas (A.submatrix f f) z := by
  classical
  let y (j : η) := ∑ i, if f i=j then z i else 0
  have hy (i : ι) : y (f i)=z i := by simp [y,f.injective.eq_iff]
  have hs (v : η→ℝ) : ∑ j, y j*v j=∑ i, z i*v (f i) := by
    simp only [y,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have he : ∑ j, y j^2=∑ i, z i^2 := by simpa only [sq,hy] using hs y
  have hi (i : ι) : ∑ j, A (f i) j*y j=∑ j, A (f i) (f j)*z j := by
    simpa only [mul_comm] using hs (A (f i))
  have hf : formaLineas A y=formaLineas (A.submatrix f f) z := by
    simp only [formaLineas,mul_assoc,← mul_sum,submatrix_apply,hs,hi]
  simpa only [he,hf] using h y

theorem brecha_menor_con_perdida {ι : Type*} [Fintype ι] [DecidableEq ι] (A J : Matrix ι ι ℝ)
    {γ d θ : ℝ} (hd : 0≤d) (h : ∀ z, γ*(∑ i, z i^2)≤formaLineas A z)
    (hdif : ∀ i j, |J i j-A i j|≤d) (hsize : (Fintype.card ι:ℝ)*d≤θ) (z : ι→ℝ) :
    (γ-θ)*(∑ i, z i^2)≤formaLineas J z := by
  let E := J-A
  have hr (i : ι) : ∑ j, |E i j|≤(Fintype.card ι:ℝ)*d := by
    simpa using sum_le_sum (s:=univ) (fun j _ => hdif i j)
  have hc (j : ι) : ∑ i, |E i j|≤(Fintype.card ι:ℝ)*d := by
    simpa using sum_le_sum (s:=univ) (fun i _ => hdif i j)
  have hn := norma_por_filas_columnas E (by positivity) hr hc
  have hh := (forma_cuadratica_le_norma E z).trans (mul_le_mul_of_nonneg_right (hn.trans hsize)
    (sum_nonneg fun i _ => sq_nonneg (z i)))
  have he : formaLineas E z=formaLineas J z-formaLineas A z := by
    simp [E,formaLineas,mul_sub,sub_mul,sum_sub_distrib]
  change |formaLineas E z|≤_ at hh
  rw [he] at hh
  rw [sub_mul]
  linarith only [(abs_le.mp hh).1,h z]

theorem brecha_menor_perturbada {ι : Type*} [Fintype ι] [DecidableEq ι] (A J : Matrix ι ι ℝ)
    {γ d : ℝ} (hd : 0≤d) (h : ∀ z, γ*(∑ i, z i^2)≤formaLineas A z)
    (hdif : ∀ i j, |J i j-A i j|≤d) (hsize : (Fintype.card ι:ℝ)*d≤γ/2) (z : ι→ℝ) :
    (γ/2)*(∑ i, z i^2)≤formaLineas J z := by
  simpa only [show γ-γ/2=γ/2 by ring] using brecha_menor_con_perdida A J hd h hdif hsize z

theorem clase_hijo_estacionario {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      PuntoTorre w p → (∀ i j, p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
      (∀ i j, q i j≤(2*C)/k) ∧
      (∀ z, (γ/2)*(∑ i, z i^2)≤formaLineas (hessianoAjustado (q.map pesoTorre)) z) := by
  let S := tasaMenor C γ
  let E := 10*C*S+2*C^2+1
  have hS : 0≤S := (tasas_insercion_positivas hC hg).2.2.2.2.1
  have hE : 0≤E := by dsimp [E]; positivity
  obtain ⟨k₁,hk₁⟩ := estabilidad_green_marginal hC hg
  obtain ⟨k₂,hk₂⟩ := exists_nat_ge (1+16*C+S+4*E/γ)
  refine ⟨max k₁ k₂,?_⟩
  intro k hk w p hp hm hgap e q hq
  let N := ((k+1:ℕ):ℝ)
  let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
  have hh : 1+16*C+S+4*E/γ≤(k:ℝ) := hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans hk)
  have hkk : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hN : 0<N := by dsimp [N]; positivity
  have hEg : 0≤4*E/γ := by positivity
  have hk0 : 0<(k:ℝ) := by linarith
  have hs : S/N≤1 := (div_le_one hN).mpr (by linarith)
  obtain ⟨hcl,_,_⟩ := hk₁ k ((le_max_left k₁ k₂).trans hk) w p hp hm hgap e q hq
  constructor
  · intro i j
    let x := p (e.1.succAbove i) (e.2.succAbove j)
    have hx : 0≤x := nonneg_of_mem_doublyStochastic hp.1
    have hx' : x≤C/N := hm _ _
    have hc : |q i j-x|≤(S/N)*x := hcl i j
    have ht : q i j≤2*(C/N) := by linarith only [(abs_le.mp hc).2,mul_le_mul_of_nonneg_right hs hx,hx']
    rw [← mul_div_assoc] at ht
    exact ht.trans (div_le_div_of_nonneg_left (by positivity) hk0 hkk)
  · have hmat := hessiano_menor_entrada (by exact_mod_cast hk0) p q e hp.1 hq.1
      ((div_le_iff₀ hN).mpr (show C≤(1/16)*N by linarith)) (div_nonneg hS hN.le) hs hm hcl
    have hd : 0≤E/N^2 := by positivity
    have hs' : (Fintype.card (LineaT k):ℝ)*(E/N^2)≤γ/2 := by
      simp only [LineaT,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
      rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hN)]
      have hNE : 4*E≤N*γ := (div_le_iff₀ hg).mp (by linarith : 4*E/γ≤N)
      nlinarith only [mul_le_mul_of_nonneg_right hkk hE,mul_le_mul_of_nonneg_right hNE hN.le]
    apply brecha_menor_perturbada ((hessianoAjustado (p.map pesoTorre)).submatrix f f)
      (hessianoAjustado (q.map pesoTorre)) hd (brecha_submatriz f _ hgap) _ hs'
    intro i j
    exact (hmat i j).trans_eq (by change 10*(C/N)*(S/N)+2*(C/N)^2+1/N^2=(10*C*S+2*C^2+1)/N^2; ring)

end Erdos725.Articulo1
