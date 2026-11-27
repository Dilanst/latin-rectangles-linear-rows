import Erdos725Articulo1.IdentidadTorre

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

theorem cota_suma_uniforme {ι : Type*} [Fintype ι] (f : ι→ℝ) {T : ℝ}
    (h : ∀ i, |f i|≤T) : |∑ i, f i| ≤ (Fintype.card ι:ℝ)*T := by
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => T) (fun i _ => h i)).trans_eq (by simp))

theorem cota_suma_doble_uniforme {ι : Type*} [Fintype ι] (f : ι→ι→ℝ) {T : ℝ}
    (h : ∀ i j, |f i j|≤T) : |∑ i, ∑ j, f i j| ≤ (Fintype.card ι:ℝ)^2*T := by
  exact (cota_suma_uniforme _ (fun i => cota_suma_uniforme _ (h i))).trans_eq (by ring)

theorem cota_tres_factores {a b c T : ℝ} (hT : 0≤T)
    (ha : |a|≤T) (hb : |b|≤T) (hc : |c|≤T) : |a*b*c|≤T^3 := by
  simp only [abs_mul]
  exact (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hT) hc (abs_nonneg _) (mul_nonneg hT hT)).trans_eq (by ring)

theorem cota_termino_cuadratico {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (v : ι→ℝ)
    {T : ℝ} (hT : 0≤T) (hK : ∀i j, |K i j|≤T) (hv : ∀i, |v i|≤T) :
    |terminoCuadratico K v| ≤ (3/4:ℝ)*(Fintype.card ι)*T^2+
      (1/2:ℝ)*(Fintype.card ι:ℝ)^2*T^3 := by
  have h2 := cota_suma_uniforme (fun i => v i*v i) (T:=T^2) (fun i => by
    dsimp only; rw [← sq,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv _) _)
  have h3 := cota_suma_doble_uniforme (fun i j => v i*(K i j*v j)) (T:=T^3)
    (fun i j => by dsimp only; rw [← mul_assoc]; exact cota_tres_factores hT (hv _) (hK _ _) (hv _))
  unfold terminoCuadratico
  apply (abs_add_le ..).trans
  simp only [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤3/4),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  simp only [dotProduct,mulVec,mul_sum]
  linarith only [h2,h3]

theorem cuadrado_resolvente_torre {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ)
    (hr : ‖b‖ < 1) :
    (CoefResidual.B b)^2*(CoefResidual.G b)^2 = CoefResidual.Der b*CoefResidual.Der b := by
  let B := CoefResidual.B b
  let G := CoefResidual.G b
  have hi : IsUnit (1-B).det := isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos b hr).ne'
  have h1 := Matrix.mul_nonsing_inv (1-B) hi
  have h2 := Matrix.nonsing_inv_mul (1-B) hi
  change (1-B)*G=1 at h1
  change G*(1-B)=1 at h2
  rw [sub_mul,one_mul] at h1
  rw [mul_sub,mul_one] at h2
  have hc := sub_right_inj.mp (h1.trans h2.symm)
  change B^2*G^2=(B*G)*(B*G)
  rw [sq,sq]
  calc
    _ = B*(B*G)*G := by simp [Matrix.mul_assoc]
    _ = B*(G*B)*G := by rw [hc]
    _ = _ := by simp [Matrix.mul_assoc]

end Erdos725.Articulo1
