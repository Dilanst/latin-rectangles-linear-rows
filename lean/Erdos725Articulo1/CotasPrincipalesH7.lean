import Erdos725Articulo1.GreenFilaMarcada
import Erdos725Articulo1.WardMargenes

open Finset Matrix

namespace Erdos725.Articulo1

theorem peso_y_exceso_H7 {x a : ℝ} (hx : 0≤x) (ha : x≤a) (hs : a≤1/8) :
    0≤pesoTorre x-x ∧ pesoTorre x-x≤(4/3)*a*x ∧ pesoTorre x≤(7/6)*x ∧
      0≤x^3/(1-2*x) ∧ x^3/(1-2*x)≤(4/3)*a^2*x := by
  have h : 0<1-2*x := by linarith
  have he : pesoTorre x-x=x^2/(1-2*x) := by
    rw [pesoTorre,show x*(1-x)=x*(1-2*x)+x^2 by ring,add_div,mul_div_cancel_right₀ _ h.ne']
    ring
  have hsmall : x^2/(1-2*x)≤(4/3)*a*x := by
    apply (div_le_iff₀ h).mpr
    nlinarith only [mul_le_mul_of_nonneg_right ha hx,mul_nonneg (mul_nonneg (hx.trans ha) hx) (show 0≤1-8*x by linarith)]
  refine ⟨he ▸ div_nonneg (sq_nonneg _) h.le,he ▸ hsmall,?_,div_nonneg (pow_nonneg hx _) h.le,?_⟩
  · nlinarith only [he,hsmall,mul_le_mul_of_nonneg_right hs hx]
  · have hi := mul_le_mul_of_nonneg_left hsmall hx
    have hix := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hx) (show 0≤a from hx.trans ha)
    rw [show x*(x^2/(1-2*x))=x^3/(1-2*x) by ring] at hi
    nlinarith only [hi,hix]

theorem cotas_fila_pesos_H7 {ι : Type*} [Fintype ι] (p : ι→ℝ) {a : ℝ}
    (hp : ∀ i,0≤p i) (he : ∀i,p i≤a) (hs : a≤1/8) (hm : ∑ i,p i=1) :
    0≤∑ i,(pesoTorre (p i)-p i) ∧ (∑ i,(pesoTorre (p i)-p i))≤(4/3)*a ∧
      0≤∑ i,(p i)^3/(1-2*p i) ∧ (∑ i,(p i)^3/(1-2*p i))≤(4/3)*a^2 := by
  have h (i) := peso_y_exceso_H7 (hp i) (he i) hs
  refine ⟨sum_nonneg (fun i _ => (h i).1),?_,sum_nonneg (fun i _ => (h i).2.2.2.1),?_⟩
  · exact (sum_le_sum (fun i _ => (h i).2.1)).trans_eq (by rw [← mul_sum,hm,mul_one])
  · exact (sum_le_sum (fun i _ => (h i).2.2.2.2)).trans_eq (by rw [← mul_sum,hm,mul_one])

theorem cota_E_main_H7 {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (hp : p∈doublyStochastic ℝ (Fin n))
    {a κ : ℝ} (hmax : ∀ i j,p i j≤a) (hsmall : a≤1/8)
    (hGreen : ∀i j, |greenTorre p i j-(1 : Matrix (LineaT n) (LineaT n) ℝ) i j|≤κ) (r c : Fin n) :
    let G := greenTorre p
    let gr := G (.inl r) (.inl r)
    let gc := G (.inr c) (.inr c)
    let gx := G (.inl r) (.inr c)
    let x := p r c
    let μr := ∑ j, (pesoTorre (p r j)-p r j)
    let μc := ∑ i, (pesoTorre (p i c)-p i c)
    let cub := (∑ j,p r j^3/(1-2*p r j))+(∑ i,p i c^3/(1-2*p i c))
    |cub+2*pesoTorre x*x-2*(pesoTorre x-x)-(gr-1)*μr/2-(gc-1)*μc/2-gx*(μr+μc)/2|≤
      (23/3)*a^2+(8/3)*a*κ := by
  obtain ⟨hpos,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  let μr := ∑ j, (pesoTorre (p r j)-p r j)
  let μc := ∑ i, (pesoTorre (p i c)-p i c)
  let x := p r c
  have hgr := hGreen (.inl r) (.inl r)
  have hgc := hGreen (.inr c) (.inr c)
  have hgx := hGreen (.inl r) (.inr c)
  simp only [Matrix.one_apply_eq,Matrix.one_apply_ne (by simp : (Sum.inl r : LineaT n)≠Sum.inr c),sub_zero] at hgr hgc hgx
  obtain ⟨hμr,hμr',hcr,hcr'⟩ := cotas_fila_pesos_H7 (p r) (hpos r) (hmax r) hsmall (hr r)
  obtain ⟨hμc,hμc',hcc,hcc'⟩ := cotas_fila_pesos_H7 (fun i => p i c) (fun i => hpos i c) (fun i => hmax i c) hsmall (hc c)
  have hk : 0≤κ := (abs_nonneg _).trans hgr
  have h1 : |(greenTorre p (.inl r) (.inl r)-1)*μr|≤κ*((4/3)*a) := by
    rw [abs_mul,abs_of_nonneg hμr]
    exact mul_le_mul hgr hμr' hμr hk
  have h2 : |(greenTorre p (.inr c) (.inr c)-1)*μc|≤κ*((4/3)*a) := by
    rw [abs_mul,abs_of_nonneg hμc]
    exact mul_le_mul hgc hμc' hμc hk
  have h3 : |greenTorre p (.inl r) (.inr c)*(μr+μc)|≤κ*((8/3)*a) := by
    rw [abs_mul,abs_of_nonneg (add_nonneg hμr hμc)]
    exact mul_le_mul hgx (by linarith only [hμr',hμc']) (add_nonneg hμr hμc) hk
  have hx : 0≤x := hpos r c
  have hxa : x≤a := hmax r c
  have hpa := peso_y_exceso_H7 hx hxa hsmall
  have ha := hx.trans hxa
  have h4 := mul_le_mul hpa.2.2.1 hxa hx (by positivity : 0≤(7/6)*x)
  have h5 := mul_le_mul_of_nonneg_left hxa ha
  have h6 := mul_le_mul_of_nonneg_left hxa (show 0≤(4/3)*a by positivity)
  have hn : 0≤pesoTorre x*x := mul_nonneg (hx.trans (by linarith only [hpa.1])) hx
  dsimp only at *
  obtain ⟨h11,h12⟩ := abs_le.mp h1
  obtain ⟨h21,h22⟩ := abs_le.mp h2
  obtain ⟨h31,h32⟩ := abs_le.mp h3
  dsimp only [μr,μc,x] at *
  apply abs_le.mpr
  constructor <;> linarith only [h11,h12,h21,h22,h31,h32,hcr,hcr',hcc,hcc',h4,h5,h6,hpa.1,hpa.2.1,hn,sq_nonneg a]

end Erdos725.Articulo1
