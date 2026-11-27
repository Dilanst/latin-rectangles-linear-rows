import Erdos725Articulo1.RegularidadPrefactor
import Erdos725Articulo1.CierreEstatica

open Finset Matrix
namespace Erdos725.Articulo1

theorem raiz_real_producto {K : ℕ} (σ : Fin K → ℝ) (s : ℝ)
    (hs : ∀ i, s^2*(σ i)^2<1) :
    raizEspectral σ (s:ℂ) = ((∏ i, Real.sqrt (1-s^2*(σ i)^2) : ℝ):ℂ) := by
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (sub_nonneg.mpr (hs i).le)]
  push_cast
  rfl

/-- Sobre el eje real la rama normalizada es la raíz positiva del determinante. -/
theorem raiz_real {K : ℕ} (T : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (hdet : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • T.map Complex.ofRealHom).det)
    (s : ℝ) (hs : ∀ i, s^2*(σ i)^2<1) :
    0<(1-s^2 • T).det ∧
    raizEspectral σ (s:ℂ) = ((Real.sqrt (1-s^2 • T).det : ℝ):ℂ) := by
  let r := ∏ i, Real.sqrt (1-s^2*(σ i)^2)
  have hr : 0<r := prod_pos (fun i _ => Real.sqrt_pos.mpr (by linarith [hs i]))
  have hh := hdet (s:ℂ)
  rw [raiz_real_producto σ s hs] at hh
  have he : (1-(s:ℂ)^2 • T.map Complex.ofRealHom).det = (((1-s^2 • T).det:ℝ):ℂ) := by
    change _ = Complex.ofRealHom (1-s^2 • T).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i=j <;> simp [hij]
  rw [he,← Complex.ofReal_pow,Complex.ofReal_inj] at hh
  change r^2=_ at hh
  rw [← hh,Real.sqrt_sq hr.le]
  exact ⟨sq_pos_of_pos hr,raiz_real_producto σ s hs⟩

noncomputable def prefactorVentana {K : ℕ} (σ : Fin K → ℝ) (z : ℂ) := raizEspectral σ 1 / raizEspectral σ z

theorem prefactor_ventana_real {K : ℕ} (T : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (hdet : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • T.map Complex.ofRealHom).det)
    (s : ℝ) (h1 : ∀ i, (σ i)^2<1) (hs : ∀ i, s^2*(σ i)^2<1) :
    prefactorVentana σ s = ((hDet T s / hDet T 1 : ℝ):ℂ) := by
  obtain ⟨hp,hb⟩ := raiz_real T σ hdet s hs
  obtain ⟨hp1,hb1⟩ := raiz_real T σ hdet 1 (by simpa using h1)
  unfold prefactorVentana
  rw [show (1:ℂ)=((1:ℝ):ℂ) by simp,hb1,hb,← Complex.ofReal_div]
  congr 1
  simp only [hDet,show (-(1:ℝ)/2)=-(1/2) by ring,Real.rpow_neg hp.le,Real.rpow_neg hp1.le,
    ← Real.sqrt_eq_rpow,inv_div_inv]

end Erdos725.Articulo1
