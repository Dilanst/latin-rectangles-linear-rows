import Erdos725Articulo1.LogFronteraH7
import Erdos725Articulo1.TrazaSchurTorre
import Erdos725Articulo1.CotasPrincipalesH7

open Matrix Finset

namespace Erdos725.Articulo1

set_option maxHeartbeats 700000

private theorem log_bloque_H7 {μ ν τ a : ℝ} (hμ : 0≤μ) (hν : 0≤ν) (hτ : 0≤τ)
    (hμ' : μ≤4/3*a) (hν' : ν≤4/3*a) (hτ' : τ≤7/6*a) (ha : a≤1/8) :
    |Real.log ((1+μ)*(1+ν)-τ^2)-μ-ν|≤2*(4/3*a)^2+2*(7/6*a)^2 := by
  let m := (1+μ)*(1+ν)
  let u := τ^2/m
  have hm : 1 ≤ m := by dsimp [m]; nlinarith only [hμ,hν,mul_nonneg hμ hν]
  have hm0 : 0 < m := by linarith
  have hu : 0≤u := by dsimp [u]; positivity
  have ht : u≤(7/6*a)^2 := (div_le_self (sq_nonneg τ) hm).trans (pow_le_pow_left₀ hτ hτ' 2)
  have ha0 : 0≤a := by linarith only [hμ,hμ']
  have hu' : u≤1/2 := ht.trans (by nlinarith only [pow_le_pow_left₀ ha0 ha 2])
  have hf : m-τ^2=m*(1-u) := by dsimp [u]; field_simp
  have h : Real.log ((1+μ)*(1+ν)-τ^2)=Real.log (1+μ)+Real.log (1+ν)+Real.log (1-u) := by
    change Real.log (m-τ^2)=_
    rw [hf,Real.log_mul hm0.ne' (by linarith : 1-u≠0)]
    dsimp only [m]
    rw [Real.log_mul (by linarith : 1+μ≠0) (by linarith : 1+ν≠0)]
  have H (x : ℝ) (hx : 0≤x) (hx' : x≤4/3*a) : |Real.log (1+x)-x|≤(4/3*a)^2 :=
    (log_resto_delta_H7 (by rw [abs_of_nonneg hx]; linarith : |x|≤1/2)).trans (pow_le_pow_left₀ hx hx' 2)
  rw [h,show Real.log (1+μ)+Real.log (1+ν)+Real.log (1-u)-μ-ν=
    (Real.log (1+μ)-μ)+(Real.log (1+ν)-ν)+Real.log (1-u) by ring]
  apply (abs_add_le ..).trans
  exact (add_le_add ((abs_add_le ..).trans (add_le_add (H _ hμ hμ') (H _ hν hν')))
    ((log_uno_menos_pequeno hu hu').trans (mul_le_mul_of_nonneg_left ht (by norm_num)))).trans_eq (by ring)

private theorem omega_linea_H7 {n : ℕ} (p : Fin (n+1)→ℝ) (e : Fin (n+1)) {a : ℝ}
    (hp : ∀j,0≤p j) (he : ∀j,p j≤a) (hs : a≤1/8) (hm : ∑j,p j=1) :
    |∑j,(kappaInsercion (p (e.succAbove j))+cDosTorre (p (e.succAbove j))/2)|≤(4/3)*a^2 := by
  have ht := Fin.sum_univ_succAbove p e
  rw [hm] at ht
  have hsum : (∑j,p (e.succAbove j))≤1 := by linarith only [ht,hp e]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j,(4/3*a^2)*p (e.succAbove j) := sum_le_sum fun j _ => by
      apply (cota_omega_frontera_H7 (hp _) ((he _).trans hs)).trans
      nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp _) (he (e.succAbove j)) 2) (hp (e.succAbove j))]
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_of_le_one_right (by positivity) hsum

noncomputable def L1H7 {n : ℕ} (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :=
  (∑j,kappaInsercion (p r (c.succAbove j)))+(∑i,kappaInsercion (p (r.succAbove i) c))+
    Real.log (bloqueMarcado (p.map pesoTorre) r c).det/2+
    (cDosTorre (p r c)+(∑ j,cDosTorre (p r (c.succAbove j)))+(∑ i,cDosTorre (p (r.succAbove i) c)))/2

theorem cota_L1_fisica_H7 {n : ℕ} {p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hp : p∈doublyStochastic ℝ _) {a : ℝ} (he : ∀ i j,p i j≤a) (hs : a≤1/8)
    (r c : Fin (n+1)) :
    |L1H7 p r c-((∑j,(pesoTorre (p r j)-p r j))+(∑i,(pesoTorre (p i c)-p i c)))/2|≤(36/5)*a^2 := by
  obtain ⟨h0,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  let μ := ∑j,(pesoTorre (p r j)-p r j)
  let ν := ∑i,(pesoTorre (p i c)-p i c)
  have H1 := cotas_fila_pesos_H7 _ (h0 r) (he r) hs (hr r)
  have H2 := cotas_fila_pesos_H7 _ (fun i => h0 i c) (fun i => he i c) hs (hc c)
  have ht := peso_y_exceso_H7 (h0 r c) (he r c) hs
  have hL := log_bloque_H7 (μ:=μ) (ν:=ν) H1.1 H2.1 (show 0≤pesoTorre (p r c) by linarith only [ht.1,h0 r c])
    H1.2.1 H2.2.1 (ht.2.2.1.trans (mul_le_mul_of_nonneg_left (he r c) (by norm_num))) hs
  have hr' : (∑j,pesoTorre (p r j))=1+μ := by dsimp [μ]; rw [sum_sub_distrib,hr]; ring
  have hc' : (∑i,pesoTorre (p i c))=1+ν := by dsimp [ν]; rw [sum_sub_distrib,hc]; ring
  let A := fun i j => kappaInsercion (p i j)+cDosTorre (p i j)/2
  have hdet := determinante_bloque_marcado (p.map pesoTorre) r c
  simp only [Matrix.map_apply,hr',hc'] at hdet
  let R := Real.log (bloqueMarcado (p.map pesoTorre) r c).det-μ-ν
  have hR : |R|≤2*(4/3*a)^2+2*(7/6*a)^2 := by dsimp only [R]; rwa [hdet]
  have hB := abs_add_le (∑j,A r (c.succAbove j)) (∑i,A (r.succAbove i) c)
  have hB' := hB.trans (add_le_add (omega_linea_H7 _ c (h0 r) (he r) hs (hr r))
    (omega_linea_H7 _ r (fun i => h0 i c) (fun i => he i c) hs (hc c)))
  have h0' := (cota_cDos_H7 (h0 r c) ((he r c).trans hs)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h0 r c) (he r c) 2) (by norm_num))
  have hI : L1H7 p r c-(μ+ν)/2=(∑j,A r (c.succAbove j))+(∑i,A (r.succAbove i) c)+R/2+cDosTorre (p r c)/2 := by
    dsimp only [L1H7,A,R]
    simp only [sum_add_distrib,←sum_div]
    ring
  change |L1H7 p r c-(μ+ν)/2|≤_
  rw [hI]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add hB' (by simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using div_le_div_of_nonneg_right hR (by norm_num : (0:ℝ)≤2))))
    (by simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using div_le_div_of_nonneg_right h0' (by norm_num : (0:ℝ)≤2))).trans
  nlinarith only [sq_nonneg a]

end Erdos725.Articulo1
