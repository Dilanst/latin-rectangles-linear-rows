import Erdos725Articulo1.RestosAccionH7
import Erdos725Articulo1.ConstantesInsercion

open Finset Matrix

namespace Erdos725.Articulo1

theorem resto_epsilon_H7 {x d : ℝ} (hx : 0≤x) (hp : x≤1/41) :
    |(derivLogTorre x+derivPesoTorre x*d-2)-(d-2)-2*x|≤12*x^2+3*x*|d-2| := by
  have hu : 0<1-2*x := by linarith
  have hv : 0<1-x := by linarith
  have hid : derivLogTorre x+2*(derivPesoTorre x-1)-2*x=
      x^2*(6-12*x+8*x^2)/((1-2*x)^2*(1-x)) := by
    unfold derivLogTorre derivPesoTorre
    field_simp [hu.ne',hv.ne']
    ring
  have hnum : 0≤6-12*x+8*x^2 := by nlinarith only [hp,sq_nonneg x]
  have hnu : 6-12*x+8*x^2≤6 := by nlinarith only [mul_nonneg hx (show 0≤1-x by linarith)]
  have hden : (1/2:ℝ)≤(1-2*x)^2*(1-x) := by
    have hu' : (9/10:ℝ)≤1-2*x := by linarith
    have hv' : (9/10:ℝ)≤1-x := by linarith
    exact (by norm_num : (1/2:ℝ)≤(9/10)^2*(9/10)).trans
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) hu' _) hv' (by norm_num) (sq_nonneg _))
  have ha : |derivLogTorre x+2*(derivPesoTorre x-1)-2*x|≤12*x^2 := by
    rw [hid,abs_of_nonneg (by positivity),div_le_iff₀ (mul_pos (sq_pos_of_pos hu) hv)]
    nlinarith only [mul_le_mul_of_nonneg_left hnu (sq_nonneg x),mul_le_mul_of_nonneg_left hden (sq_nonneg x)]
  have hb : 0≤derivPesoTorre x-1 := by
    rw [derivPesoTorre,sub_nonneg,le_div_iff₀ (sq_pos_of_pos hu)]
    nlinarith only [mul_nonneg hx (show 0≤1-x by linarith)]
  have hb' := (tasas_insercion_precisas hx hp (s:=0) (by norm_num)).1
  have hh := abs_add_le (derivLogTorre x+2*(derivPesoTorre x-1)-2*x) ((derivPesoTorre x-1)*(d-2))
  rw [abs_mul,abs_of_nonneg hb] at hh
  rw [show derivLogTorre x+derivPesoTorre x*d-2-(d-2)-2*x=
      (derivLogTorre x+2*(derivPesoTorre x-1)-2*x)+(derivPesoTorre x-1)*(d-2) by ring]
  exact hh.trans (add_le_add ha (mul_le_mul_of_nonneg_right hb' (abs_nonneg _)))

theorem epsilon_H7 {x d a κ : ℝ} (hx : 0≤x) (hp : x≤a) (ha : a≤1/41) (hd : |d-2|≤4*κ)
    (hg : 4*κ≤1/10) :
    let ε := derivLogTorre x+derivPesoTorre x*d-2
    |ε-(d-2)-2*x|≤12*a^2+12*a*κ ∧ |ε|≤4*κ+5*a := by
  let ε := derivLogTorre x+derivPesoTorre x*d-2
  have h := resto_epsilon_H7 hx (hp.trans ha) (d:=d)
  have h0 : 0≤a := hx.trans hp
  have hh := mul_le_mul hp hd (abs_nonneg _) h0
  have h2 := pow_le_pow_left₀ hx hp 2
  refine ⟨by linarith only [h,hh,h2],?_⟩
  have hs : 12*x^2+3*x*|d-2|≤3*x := by
    nlinarith only [mul_le_mul_of_nonneg_left (hp.trans ha) hx,
      mul_le_mul_of_nonneg_left (hd.trans hg) hx,hx]
  have hh' := abs_add_le (ε-(d-2)-2*x) (d-2+2*x)
  rw [show ε-(d-2)-2*x+(d-2+2*x)=ε by ring] at hh'
  have H := abs_add_le (d-2) (2*x)
  rw [abs_of_nonneg (by positivity : 0≤2*x)] at H
  exact hh'.trans ((add_le_add h H).trans (by linarith only [hs,hp,hd]))

/-- E_X separado en la casilla marcada, la frontera y el interior. Las hipótesis de
sumabilidad son las cotas de masas y Green en esas dos partes finitas. -/
theorem costo_X_H7 {ι : Type*} (F I : Finset ι) (τ ε G e : ι→ℝ)
    {v₀ ε₀ G₀ e₀ t E κ T M : ℝ} (ht : 0≤t) (hE : 0≤E) (hk : 0≤κ) (hT : 0≤T)
    (h0 : |v₀|≤t) (he0 : |ε₀|≤E) (hg0 : |G₀|≤21/10) (herr0 : |e₀|≤T)
    (hF : ∀i∈F,0≤τ i) (hI : ∀i∈I,0≤τ i) (hm : ∑i∈F,τ i≤7/3)
    (hmI : ∑i∈I,τ i*|G i|≤(7/3)*M)
    (hε : ∀i∈F,|ε i|≤E) (hG : ∀i∈F,|G i-1|≤4*κ)
    (heF : ∀i∈F,|e i|≤T) (heI : ∀i∈I,|e i|≤T) :
    |v₀*ε₀*G₀+(∑i∈F,τ i*(ε i*(G i-1)))+(∑i∈F,τ i*e i)+(∑i∈I,τ i*G i*e i)-e₀|≤
      (21/10)*t*E+(28/3)*E*κ+T*((7/3)*M+10/3) := by
  have h1 : |v₀*ε₀*G₀|≤(21/10)*t*E := by
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul h0 he0 (abs_nonneg _) ht) hg0 (abs_nonneg _) (mul_nonneg ht hE)).trans_eq (by ring)
  have h2 := cota_ponderada_H7 F τ (fun i => ε i*(G i-1)) hF (fun i hi => by
    rw [abs_mul]; exact mul_le_mul (hε i hi) (hG i hi) (abs_nonneg _) hE) hm (mul_nonneg hE (by positivity))
  have h3 := cota_ponderada_H7 F _ _ hF heF hm hT
  have h4 : |∑i∈I,τ i*G i*e i|≤((7/3)*M)*T := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑i∈I,(τ i*|G i|)*T := sum_le_sum fun i hi => by
        rw [abs_mul,abs_mul,abs_of_nonneg (hI i hi)]
        exact mul_le_mul_of_nonneg_left (heI i hi) (mul_nonneg (hI i hi) (abs_nonneg _))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hmI hT
  apply (abs_sub ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add h1 h2)) h3)) h4)) herr0).trans_eq
  ring

end Erdos725.Articulo1
