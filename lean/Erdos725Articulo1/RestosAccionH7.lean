import Erdos725Articulo1.CotasPrincipalesH7

open Finset Matrix

namespace Erdos725.Articulo1

theorem cota_ponderada_H7 {ι : Type*} (s : Finset ι) (w f : ι→ℝ) {A B : ℝ}
    (hw : ∀i∈s,0≤w i) (hf : ∀i∈s,|f i|≤B) (hm : ∑i∈s,w i≤A) (hB : 0≤B) :
    |∑i∈s,w i*f i|≤A*B := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i∈s,w i*B := sum_le_sum fun i hi => by
      rw [abs_mul,abs_of_nonneg (hw i hi)]; exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm hB

theorem resto_accion_primero_H7 {ι : Type*} (s : Finset ι) (v β : ι→ℝ) {a κ : ℝ}
    (hv : ∀i∈s,0≤v i) (hm : ∑i∈s,v i≤(8/3)*a) (hb : ∀i∈s,|β i|≤2*κ) (hk : 0≤κ) :
    |(∑i∈s,v i*β i)/2|≤(8/3)*a*κ := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [cota_ponderada_H7 s _ _ hv hb hm (by positivity)]

theorem resto_accion_dos_tres_H7 {ι : Type*} [Fintype ι] (ρ β z : ι→ℝ) {R κ Z : ℝ}
    (hm : (∑i,|ρ i|)≤R) (hk : 0≤κ) (hZ : 0≤Z) (hb : ∀i,|β i|≤2*κ) (hz : ∀i,|z i|≤Z) :
    |-(β ⬝ᵥ ρ)/2|≤κ*R ∧ |z ⬝ᵥ ρ|≤Z*R := by
  have hdot (v : ι→ℝ) {B : ℝ} (hv : ∀i,|v i|≤B) (hb0 : 0≤B) : |v ⬝ᵥ ρ|≤B*R := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i, B*|ρ i| := sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm hb0
  refine ⟨?_,hdot z hz hZ⟩
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hdot β hb (by positivity)]

theorem resto_accion_cuatro_H7 {ι : Type*} (s : Finset ι) (τ v : ι→ℝ) {k Z : ℝ}
    (hτ : ∀i∈s,0≤τ i) (hm : ∑i∈s,τ i≤(7/6)*k) (hz : ∀i∈s,|v i|≤2*Z) :
    |-(∑i∈s,τ i*(v i)^2)/2|≤(7/3)*k*Z^2 := by
  have h2 (i) (hi : i∈s) : |(v i)^2|≤(2*Z)^2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i hi) _
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [cota_ponderada_H7 s τ (fun i => (v i)^2) hτ h2 hm (sq_nonneg _)]

theorem resto_accion_cinco_H7 {ι : Type*} (s : Finset ι) (τ v R : ι→ℝ) {k σ : ℝ}
    (hτ : ∀i∈s,0≤τ i) (hm : ∑i∈s,τ i≤(7/6)*k) (hs : 0≤σ) (hv : ∀i∈s,|v i|≤σ)
    (hTaylor : ∀i∈s,|R i|≤(3/10)*τ i*|v i|^3) :
    |-(∑i∈s,R i)|≤(35/100)*k*σ^3 := by
  rw [abs_neg]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑i∈s, τ i*((3/10)*σ^3) := sum_le_sum fun i hi => (hTaylor i hi).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv i hi) _) (by positivity [hτ i hi])).trans_eq (by ring))
    _ ≤ _ := by rw [← sum_mul]; exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)

theorem log_resto_delta_H7 {x : ℝ} (hx : |x|≤1/2) : |Real.log (1+x)-x|≤x^2 := by
  let F := fun u : ℝ => Real.log (1+u*x)-u*x+(u*x)^2
  have h0 (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) : |u*x|≤1/2 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hx
  have hd (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) : HasDerivAt F (u*x^2*(1+2*u*x)/(1+u*x)) u := by
    have h1 : 0<1+u*x := by linarith [(abs_le.mp (h0 u hu)).1]
    have hlin := (hasDerivAt_id u).mul_const x
    have ha := ((((hlin.const_add 1).log h1.ne').sub hlin).add (hlin.pow 2))
    convert ha using 1
    simp only [id_eq,one_mul]
    field_simp
    ring
  have hm : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun u hu => (hd _ hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd _ (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u∈Set.Icc (0:ℝ) 1 := interior_subset hu
      rw [(hd u hu').deriv]
      have hl := (abs_le.mp (h0 u hu')).1
      exact div_nonneg (mul_nonneg (mul_nonneg hu'.1 (sq_nonneg _)) (by linarith)) (by linarith)
  have hb := hm (show 0∈Set.Icc (0:ℝ) 1 by norm_num) (show 1∈Set.Icc (0:ℝ) 1 by norm_num) zero_le_one
  simp [F] at hb
  have hu := Real.log_le_sub_one_of_pos (show 0<1+x by linarith [(abs_le.mp hx).1])
  exact abs_le.mpr ⟨by linarith,by linarith [sq_nonneg x]⟩

theorem resto_delta_dos_H7 {p X a Xb : ℝ} (hp : 0<p) (ha : p≤a) (hs : a≤1/8) (hx : |X|≤Xb) :
    |(pesoTorre p/(2*p))*X-X/2|≤(2/3)*a*Xb := by
  have hden : 0<1-2*p := by linarith
  have he : (pesoTorre p/(2*p))*X-X/2=(p/(1-2*p))*X/2 := by
    have hw : pesoTorre p=p*(1+p/(1-2*p)) := by
      rw [pesoTorre,show p*(1-p)=p*(1-2*p)+p^2 by ring,add_div,mul_div_cancel_right₀ _ hden.ne']
      ring
    rw [hw,show p*(1+p/(1-2*p))/(2*p)=(1+p/(1-2*p))/2 by
      rw [mul_comm 2 p,mul_div_mul_left _ _ hp.ne']]
    ring
  have hratio : p/(1-2*p)≤(4/3)*a := (div_le_iff₀ hden).mpr (by
    nlinarith only [ha,mul_nonneg (hp.le.trans ha) (show 0≤1-8*p by linarith)])
  rw [he,abs_div,abs_mul,abs_of_nonneg (div_nonneg hp.le hden.le),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul hratio hx (abs_nonneg _) (show 0≤(4/3)*a by positivity [hp.le.trans ha])]

end Erdos725.Articulo1
