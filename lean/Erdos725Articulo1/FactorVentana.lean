import Erdos725Articulo1.DiscoFisico
import Erdos725Articulo1.TaylorReal

open Finset Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Topology
namespace Erdos725.Articulo1

theorem producto_ventana_fisico {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (hd : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det)
    (s : ℝ) (h1 : ∀ i, (σ i)^2<1) (hs : ∀ i, s^2*(σ i)^2<1) :
    Real.sqrt (detNormal D)*polinomioMenores (D-U K) s =
      (prefactorVentana σ s).re * (interpolantePolar (D-U K) σ s).re := by
  let T := (D-U K)ᵀ*(D-U K)
  obtain ⟨hp,hb⟩ := raiz_real T σ hd s hs
  obtain ⟨hp1,hb1⟩ := raiz_real T σ hd 1 (by simpa using h1)
  simp only [Complex.ofReal_one,one_pow,one_smul] at hb1
  rw [prefactorVentana,interpolantePolar,menoresComplejos_real,hb,hb1,← Complex.ofReal_div,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
  change Real.sqrt (1-T).det * _ = _
  field_simp [(Real.sqrt_pos.mpr hp).ne']

theorem segundo_del_prefactor {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ)
    {r : ℝ} (hr : 0<r) (hg : ‖D-U n‖<1)
    (hd : AnalyticAt ℂ (prefactorVentana σ) 1)
    (he : ∀ s : ℝ, |s-1|<r → prefactorVentana σ s =
       ((hDet ((D-U n)ᵀ*(D-U n)) s / hDet ((D-U n)ᵀ*(D-U n)) 1 : ℝ):ℂ)) :
    fe D = (coefFisico D (1:ℂ)).re + (coefEnUno (prefactorVentana σ) 2).re := by
  let T := (D-U n)ᵀ*(D-U n)
  have hEq : (fun y : ℝ => (prefactorVentana σ y).re) =ᶠ[𝓝 1] fun s => hDet T s/hDet T 1 := by
    filter_upwards [Metric.ball_mem_nhds (1:ℝ) hr] with s hs
    rw [he s (by simpa [mem_ball,Real.dist_eq] using hs),Complex.ofReal_re]
  have hh : deriv (fun t => hDet T t/hDet T 1) = fun y => deriv (hDet T) y/hDet T 1 :=
    funext (fun y => deriv_div_const _)
  rw [segundo_coef_real _ hd,hEq.deriv.deriv_eq,hh,deriv_div_const]
  have hc := coefFisico_real D 1
  rw [Complex.ofReal_one] at hc
  rw [hc,Complex.ofReal_re]
  have hd2 := segunda_hDet_gram (D-U n) hg
  change deriv (deriv (hDet T)) 1/hDet T 1 = _ at hd2
  simp only [one_smul,Propagador.simetrico,fe,hd2]

end Erdos725.Articulo1
