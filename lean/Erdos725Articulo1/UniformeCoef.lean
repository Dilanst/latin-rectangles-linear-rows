import Erdos725Articulo1.CoefResidual

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.CoefResidual

/-- Expresión escalar de la constante, con u igual a n veces la cota diagonal. -/
noncomputable def majC3 (r g u : ℝ) : ℝ :=
  let G := (1-r^2)⁻¹
  3/2*G + G^2*(1+r^2*g/2) +
    ((3/2 + r/(1-r))*G^2*u + 2/3*G^3*g +
    2*max 1 g*r^2*G^2 + 2/3*G^3*r^2*Real.sqrt (g*u))

theorem c3_escalar {n : ℕ} (b : Mat n) (g δ : ℝ) :
    Constante3 b g δ = majC3 ‖b‖ g ((n:ℝ)*δ) := by
  simp only [Constante3, ConstanteRem, Gamma, majC3, mul_assoc]

theorem majC3_mono {r s g h u w : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1)
    (hg : 0 ≤ g) (hgh : g ≤ h) (hu : 0 ≤ u) (huw : u ≤ w) : majC3 r g u ≤ majC3 s h w := by
  have hs0 := hr.trans hrs
  have hr1 := hrs.trans_lt hs
  have hr2 : r^2 ≤ s^2 := by gcongr
  have hs' : 0 < 1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1+s by linarith)]
  have hr' : 0 < 1-r^2 := by linarith
  have hG : (1-r^2)⁻¹ ≤ (1-s^2)⁻¹ := inv_anti₀ hs' (by linarith)
  have hden : 0 < 1-s := sub_pos.mpr hs
  have hquot : r/(1-r) ≤ s/(1-s) := by gcongr
  have hmax : max 1 g ≤ max 1 h := max_le_max_left _ hgh
  unfold majC3
  dsimp only
  gcongr
  all_goals first | positivity | assumption | linarith

/-- Uniformidad de C₃ para todo c<1 y toda cota de norma r<1 [clase.tex:40-45]. -/
theorem cota_uniforme_C3 {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hm : m < n)
    {c r : ℝ} (hc : c < 1) (hm' : (m:ℝ) ≤ c*n) (hr : r < 1) (hnorm : ‖Centrada σ‖ ≤ r) :
    let g := c/(1-c)
    Constante3 (Centrada σ) (Razon m n) (CotaDiagonal m n) ≤ majC3 r g (g^2 + 2*g^3/(1-c)) := by
  dsimp only
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hmd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have ht : (m:ℝ)/n ≤ c := (div_le_iff₀ hn).mpr hm'
  have hc0 : 0 ≤ c := (by positivity : 0 ≤ (m:ℝ)/n).trans ht
  have ht1 : 0 < 1-(m:ℝ)/n := by linarith
  have hg0 : 0 ≤ Razon m n := div_nonneg (Nat.cast_nonneg m) hmd.le
  have hgc : Razon m n ≤ c/(1-c) := by
    unfold Razon
    apply (div_le_div_iff₀ hmd (by linarith)).mpr
    nlinarith
  have hD : (n:ℝ) * CotaDiagonal m n = (Razon m n)^2/n + 2*(Razon m n)^3/(1-(m:ℝ)/n) := by
    unfold CotaDiagonal
    field_simp
  rw [c3_escalar, hD]
  apply majC3_mono (norm_nonneg (Centrada σ)) hnorm hr hg0 hgc (by positivity)
  apply add_le_add
  · calc
      _ ≤ (Razon m n)^2 := div_le_self (sq_nonneg _) hn1
      _ ≤ _ := by gcongr
  · have hp : 0 ≤ c/(1-c) := hg0.trans hgc
    have hpos : 0 < 1-c := sub_pos.mpr hc
    have hnum : 0 ≤ 2*(c/(1-c))^3 := by positivity
    gcongr

end Erdos725.Articulo1.CoefResidual
