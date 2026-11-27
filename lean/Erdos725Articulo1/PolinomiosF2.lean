import Erdos725Articulo1.TaylorFormal
import Erdos725Articulo1.FactorizacionFormal

open Finset Matrix PowerSeries

namespace Erdos725.Articulo1.Diagramas

variable {K : ℕ} {R S : Type*} [CommRing R] [CommRing S]

private noncomputable def Rpol (b : Matrix (Fin K) (Fin K) ℝ) (c : ℝ→+*R) (x : R) :=
  ∑ I : Finset (Fin K), x^I.card*c (sumaMenores b I)

private noncomputable def Dpol (b : Matrix (Fin K) (Fin K) ℝ) (c : ℝ→+*R) (x : R) :=
  (1-x^2 • (bᵀ*b).map c).det

private theorem Rpol_map (b : Matrix (Fin K) (Fin K) ℝ) (c : ℝ→+*R) (x : R) (g : R→+*S) :
    g (Rpol b c x)=Rpol b (g.comp c) (g x) := by simp [Rpol]

private theorem Dpol_map (b : Matrix (Fin K) (Fin K) ℝ) (c : ℝ→+*R) (x : R) (g : R→+*S) :
    g (Dpol b c x)=Dpol b (g.comp c) (g x) := by
  rw [Dpol,RingHom.map_det,Dpol]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [RingHom.mapMatrix,Matrix.map_apply,Matrix.mul_apply,h]

noncomputable def mapeaF2 (s : ℂ) : PowerSeries ℝ →+* PowerSeries ℂ :=
  (rescale s).comp (PowerSeries.map Complex.ofRealHom)

private theorem delta_de_polinomio (b : Matrix (Fin K) (Fin K) ℝ) : deltaFormal b=Dpol b C X := by
  rw [delta_gram,Dpol,Matrix.map_mul,transpose_map]

private theorem normaliza_C (s : ℂ) : (mapeaF2 s).comp (C : ℝ→+*PowerSeries ℝ) =
    (C : ℂ→+*PowerSeries ℂ).comp Complex.ofRealHom := by
  ext x n
  cases n <;> simp [mapeaF2]

private theorem normaliza_poly_C (s : ℂ) :
    (Polynomial.coeToPowerSeries.ringHom : Polynomial ℂ→+*PowerSeries ℂ).comp
      (Polynomial.C.comp Complex.ofRealHom) = (mapeaF2 s).comp C := by
  rw [normaliza_C]
  ext x n
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

private theorem normaliza_eval_C (z : ℂ) :
    (Polynomial.evalRingHom z).comp (Polynomial.C.comp Complex.ofRealHom) = Complex.ofRealHom := by
  ext y; simp

private theorem normaliza_X (s : ℂ) : mapeaF2 s X = C s*X := by simp [mapeaF2,rescale_X]

theorem taylor_menores_reescalado (b : Matrix (Fin K) (Fin K) ℝ) (s : ℂ) :
    taylorFormal (fun z : ℂ => menoresComplejos b (s*z)) = mapeaF2 s (menoresFormal b) := by
  let p := Rpol b (Polynomial.C.comp Complex.ofRealHom) (Polynomial.C s*Polynomial.X)
  have he (z : ℂ) : menoresComplejos b (s*z)=p.eval z := by
    change Rpol b Complex.ofRealHom (s*z) = Polynomial.evalRingHom z _
    rw [Rpol_map,normaliza_eval_C]
    simp
  simp_rw [he]
  rw [polinomio_taylorFormal]
  change Polynomial.coeToPowerSeries.ringHom p = mapeaF2 s (Rpol b C X)
  dsimp only [p]
  rw [Rpol_map,Rpol_map,normaliza_poly_C s,normaliza_X]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

theorem taylor_determinante_reescalado (b : Matrix (Fin K) (Fin K) ℝ) (s : ℂ) :
    taylorFormal (fun z : ℂ => (1-(s*z)^2 • (bᵀ*b).map Complex.ofRealHom).det) =
      mapeaF2 s (deltaFormal b) := by
  let p := Dpol b (Polynomial.C.comp Complex.ofRealHom) (Polynomial.C s*Polynomial.X)
  have he (z : ℂ) : Dpol b Complex.ofRealHom (s*z)=p.eval z := by
    change Dpol b Complex.ofRealHom (s*z) = Polynomial.evalRingHom z _
    rw [Dpol_map,normaliza_eval_C]
    simp
  change taylorFormal (fun z : ℂ => Dpol b Complex.ofRealHom (s*z)) = _
  simp_rw [he]
  rw [polinomio_taylorFormal,delta_de_polinomio]
  change Polynomial.coeToPowerSeries.ringHom p = mapeaF2 s (Dpol b C X)
  dsimp only [p]
  rw [Dpol_map,Dpol_map,normaliza_poly_C s,normaliza_X]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

end Erdos725.Articulo1.Diagramas
