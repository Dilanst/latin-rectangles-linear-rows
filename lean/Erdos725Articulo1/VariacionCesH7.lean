import Erdos725Articulo1.TaylorMarginalH7
import Erdos725Articulo1.CotasPrincipalesH7

open Matrix Finset
namespace Erdos725.Articulo1

noncomputable def costeCambioH7 (C G A : ℝ) := C*(G+A)
noncomputable def costeErrorPesoH7 (C G A : ℝ) := C*A+(4/3)*C^2*G
noncomputable def coste_C_H7 (C G A : ℝ) :=
  (24*C^2+costeCambioH7 C G A)*costeCambioH7 C G A+C*costeErrorPesoH7 C G A
noncomputable def coste_E_H7 (C G A : ℝ) :=
  let V := costeCambioH7 C G A
  (G+4*C)*costeErrorPesoH7 C G A+3*(48*C^2+2*V)*V+2*C*V*G

/-- Estimación por celda de C y E. Usa la aproximación del punto del menor en la variable
marginal, que ya incluye la perturbación de sus potenciales. -/
theorem variacion_CE_casilla_H7 {k C G A p q g d : ℝ} (hk : 1≤k)
    (hC : 0≤C) (hG : 0≤G) (hA : 0≤A) (he : 2*(C/k)≤1/8) (hsize : G+A≤k)
    (hp : 0≤p) (hq : 0≤q) (hmax : p≤C/k) (hgreen : |g|≤G/k) (hdiag : |d-2|≤G/k)
    (hchild : |q-p+p*g|≤p*(A/k^2)) :
    |-(cDosTorre q-cDosTorre p)/2+p*pesoTorre p*g|≤coste_C_H7 C G A/k^4 ∧
    |-(q-p)*(d-2)-(excesoPesoH7 q-excesoPesoH7 p)*d-
        pesoTorre p*g*(d-2)-4*p*pesoTorre p*g|≤coste_E_H7 C G A/k^4 := by
  let V := costeCambioH7 C G A
  let P := costeErrorPesoH7 C G A
  have hk0 : 0<k := by linarith
  have hac : 0≤C/k := div_nonneg hC hk0.le
  have hV : 0≤V := by dsimp [V,costeCambioH7]; positivity
  have hP : 0≤P := by dsimp [P,costeErrorPesoH7]; positivity
  have ha' : A/k^2≤A/k := div_le_div_of_nonneg_left hA hk0 (by nlinarith only [mul_le_mul_of_nonneg_left hk hk0.le])
  have hd0 : |q-p|≤p*((A+G)/k) := by
    have h := abs_sub (q-p+p*g) (p*g)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hp] at h
    apply h.trans ((add_le_add (hchild.trans (mul_le_mul_of_nonneg_left ha' hp)) (mul_le_mul_of_nonneg_left hgreen hp)).trans_eq _)
    ring
  have hsmall := (div_le_one hk0).mpr (show A+G≤k by linarith)
  have hqa : q≤2*(C/k) := by linarith only [(abs_le.mp (hd0.trans (mul_le_of_le_one_right hp hsmall))).2,hmax]
  have hd : |q-p|≤V/k^2 := hd0.trans ((mul_le_mul_of_nonneg_right hmax (by positivity : 0≤(A+G)/k)).trans_eq (by dsimp [V,costeCambioH7]; ring))
  have hA3 : |q-p+p*g|≤C*A/k^3 := hchild.trans ((mul_le_mul_of_nonneg_right hmax (by positivity : 0≤A/k^2)).trans_eq (by ring))
  have hw := peso_y_exceso_H7 hp hmax (show C/k≤1/8 by linarith)
  have hwp : |pesoTorre p-p|≤(4/3)*C^2/k^2 := by
    rw [abs_of_nonneg hw.1]
    apply hw.2.1.trans
    exact (mul_le_mul_of_nonneg_left hmax (by positivity : 0≤(4/3)*(C/k))).trans_eq (by ring)
  have hP3 : |q-p+pesoTorre p*g|≤P/k^3 := by
    rw [show q-p+pesoTorre p*g=(q-p+p*g)+(pesoTorre p-p)*g by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact (add_le_add hA3 (mul_le_mul hwp hgreen (abs_nonneg _) (by positivity))).trans_eq (by dsimp [P,costeErrorPesoH7]; ring)
  have h3 : |d|≤3 := by
    have h := abs_add_le (d-2) 2
    rw [sub_add_cancel,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,hdiag,(div_le_one hk0).mpr (show G≤k by linarith)]
  obtain ⟨hL,hE⟩ := errores_marginales_H7 hp hq hmax hqa he
  let L := -(cDosTorre q-cDosTorre p)/2-p*(q-p)
  let T := (excesoPesoH7 q-excesoPesoH7 p)-2*p*(q-p)
  have hL' : |L|≤(24*C^2+V)*V/k^4 := hL.trans ((mul_le_mul (add_le_add le_rfl hd) hd (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have hT' : |T|≤(48*C^2+2*V)*V/k^4 := hE.trans ((mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2)))
    hd (abs_nonneg _) (by positivity)).trans_eq (by ring))
  constructor
  · rw [show -(cDosTorre q-cDosTorre p)/2+p*pesoTorre p*g=L+p*(q-p+pesoTorre p*g) by dsimp only [L]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hp]
    exact (add_le_add hL' (mul_le_mul hmax hP3 (abs_nonneg _) hac)).trans_eq (by dsimp only [coste_C_H7,V,P]; ring)
  · let R := q-p+pesoTorre p*g
    rw [show -(q-p)*(d-2)-(excesoPesoH7 q-excesoPesoH7 p)*d-pesoTorre p*g*(d-2)-4*p*pesoTorre p*g=
      -(R*(d-2)+T*d+(2*p*(q-p))*(d-2)+4*p*R) by dsimp only [R,T]; ring,abs_neg]
    have htr : |R*(d-2)|≤(P/k^3)*(G/k) := by rw [abs_mul]; exact mul_le_mul hP3 hdiag (abs_nonneg _) (by positivity)
    have ht3 : |T*d|≤((48*C^2+2*V)*V/k^4)*3 := by rw [abs_mul]; exact mul_le_mul hT' h3 (abs_nonneg _) (by positivity)
    have hp2 : |2*p|≤2*(C/k) := by rw [abs_of_nonneg (by positivity)]; linarith
    have hp4 : |4*p|≤4*(C/k) := by rw [abs_of_nonneg (by positivity)]; linarith
    have hz : |(2*p*(q-p))*(d-2)|≤(2*(C/k)*(V/k^2))*(G/k) := by
      rw [abs_mul,abs_mul (2*p) (q-p)]
      exact mul_le_mul (mul_le_mul hp2 hd (abs_nonneg _) (by positivity)) hdiag (abs_nonneg _) (by positivity)
    have hy : |4*p*R|≤(4*(C/k))*(P/k^3) := by rw [abs_mul]; exact mul_le_mul hp4 hP3 (abs_nonneg _) (by positivity)
    apply (abs_add_le ..).trans
    apply (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add htr ht3)) hz)) hy).trans_eq
    dsimp only [coste_E_H7,V,P]
    ring

end Erdos725.Articulo1
