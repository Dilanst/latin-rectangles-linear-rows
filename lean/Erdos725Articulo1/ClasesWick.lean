import Erdos725Articulo1.NormaWick
import Erdos725Articulo1.SerieVertice
import Erdos725Articulo1.EtiquetasDiagramas

open Finset PowerSeries
namespace Erdos725.Articulo1.Diagramas

theorem Mayorada.suma_finita {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ) (a : ι → ℝ)
    {r : ℝ} (hr : 0≤r) (h : ∀ i∈s, Mayorada r (f i) (a i)) :
    Mayorada r (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mayorada_c r 0
  | insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (by simp)).suma hr (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Para una composición fija se cuenta cada soporte una vez, con su factor binomial. -/
theorem coef_por_tipo {K j v : ℕ} (hK : 0<K) (hv : v≤2*j) {a b : ℝ}
    (ha : 1≤a) (hab : 2*a≤b^2) :
    (((2*K).choose v : ℝ)*(Nat.doubleFactorial (2*(v+j)-1):ℝ)*(a/K)^(v+j)) ≤
      (48*a^2*b^2*j/K)^j := by
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  have h0 : 0≤a := by linarith
  have hf : 0<(v.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos v
  have hpow : 1≤2*a := by linarith
  have hc : (((2*K).choose v:ℕ):ℝ)≤(2*(K:ℝ))^v/(v.factorial:ℝ) := by
    exact_mod_cast (Nat.choose_le_pow_div (α:=ℝ) v (2*K))
  have hm : Nat.doubleFactorial (2*(v+j)-1) ≤ (8^j*(3*j)^j)*v.factorial := calc
    _ ≤ 2^(v+j)*(v+j).factorial := cota_doble_factorial _
    _ ≤ 2^(3*j)*((3*j)^j*v.factorial) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      ((cota_cociente_factorial v j).trans (by gcongr; omega))
    _ = _ := by rw [pow_mul]; norm_num; ring
  have hmul : (Nat.doubleFactorial (2*(v+j)-1):ℝ) ≤ (8^j*(3*(j:ℝ))^j)*v.factorial := by exact_mod_cast hm
  calc
    _ ≤ ((2*(K:ℝ))^v/(v.factorial:ℝ))*((8^j*(3*(j:ℝ))^j)*v.factorial)*(a/K)^(v+j) := by gcongr
    _ = ((2*a)^v*(8^j*(3*(j:ℝ))^j))*(a^j/K^j) := by
      simp only [pow_add,div_pow,mul_pow]; field_simp
    _ ≤ ((2*a)^(2*j)*(8^j*(3*(j:ℝ))^j))*(a^j/K^j) := by
      gcongr
      exact hpow
    _ = (96*a^3*j/K)^j := by simp only [pow_mul,← mul_pow,← div_pow]; congr 1; ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ hk.le
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg j)
      nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hab)]

/-- La lista de ocurrencias admite cualquier orden. Las casillas de un mismo soporte se
recorren con sus multiplicidades. Una composición de 2j recoge los grados menos dos. -/
theorem suma_por_composiciones {ι : Type*} [Fintype ι] {K j : ℕ} (hK : 0<K) (hj : 0<j)
    (hc : Fintype.card ι=2*K) {r a b : ℝ} (hr : 0≤r) (ha : 1≤a) (hab : 2*a≤b^2)
    (Cen : ι → ι → PowerSeries ℝ) (hC : ∀ i t, Mayorada r (Cen i t) (a/K))
    (l : Composition (2*j) → Finset ι → List ι)
    (hl : ∀ (c : Composition (2*j)) s, s.card=c.length → (l c s).length=2*(c.length+j))
    (u : Composition (2*j) → Finset ι → ℝ) (hu : ∀ c s, |u c s|≤1) :
    Mayorada r (∑ c : Composition (2*j), ∑ s ∈ (univ : Finset ι).powersetCard c.length,
      PowerSeries.C (u c s) * wick Cen (c.length+j) (l c s))
      ((192*a^2*b^2*j/K)^j/2) := by
  classical
  have h0 : 0≤a := by linarith
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  have one (c : Composition (2*j)) : Mayorada r
      (∑ s ∈ (univ : Finset ι).powersetCard c.length, PowerSeries.C (u c s)*wick Cen (c.length+j) (l c s))
      ((48*a^2*b^2*j/K)^j) := by
    let w := (Nat.doubleFactorial (2*(c.length+j)-1):ℝ)*(a/K)^(c.length+j)
    have hw : 0≤w := by dsimp [w]; positivity
    have inner := Mayorada.suma_finita ((univ : Finset ι).powersetCard c.length)
      (fun s => PowerSeries.C (u c s)*wick Cen (c.length+j) (l c s)) (fun _ => w) hr
      (fun s hs => ((mayorada_c r (u c s)).producto hr (mayorada_wick hr Cen hC _ _ (hl c s
        (mem_powersetCard.mp hs).2))).mono (by change |u c s| * w≤w; nlinarith [mul_nonneg hw (sub_nonneg.mpr (hu c s))]))
    apply inner.mono
    simp only [sum_const,card_powersetCard,card_univ,hc,nsmul_eq_mul,w]
    rw [← mul_assoc]
    exact coef_por_tipo hK c.length_le ha hab
  apply (Mayorada.suma_finita univ _ (fun _ => (48*a^2*b^2*j/K)^j) hr (fun c _ => one c)).mono
  simp only [sum_const,card_univ,composition_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h2 : (2:ℝ)^(2*j-1)*2=4^j := by
    rw [← pow_succ,show 2*j-1+1=2*j by omega,pow_mul]; norm_num
  apply le_of_eq
  rw [eq_div_iff (by norm_num : (2:ℝ)≠0)]
  calc
    _ = 4^j*(48*a^2*b^2*j/K)^j := by rw [← h2]; ring
    _ = _ := by rw [← mul_pow]; congr 1; ring

end Erdos725.Articulo1.Diagramas
