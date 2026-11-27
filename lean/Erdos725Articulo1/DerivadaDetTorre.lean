import Erdos725Articulo1.RamaPeso
import Erdos725Articulo1.JacobiReal
import Erdos725Articulo1.DeterminanteHessiano

open Finset Matrix
open scoped Matrix.Norms.Elementwise
namespace Erdos725.Articulo1

theorem derivada_logdet_curva {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} (hA : HasDerivAt A D 0)
    (hi : IsUnit (A 0).det) :
    HasDerivAt (fun t => Real.log (A t).det) (((A 0)⁻¹*D).trace) 0 := by
  let f (P : Matrix ι ι ℝ) := Real.log P.det
  have hs : DifferentiableAt ℝ f (A 0) := by
    unfold f
    apply DifferentiableAt.log _ hi.ne_zero
    change DifferentiableAt ℝ (fun P : Matrix ι ι ℝ => P.det) (A 0)
    simp only [Matrix.det_apply]
    apply DifferentiableAt.fun_sum
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp only [h,one_smul]
      change DifferentiableAt ℝ (fun P : ι → ι → ℝ => ∏ i,P (σ i) i) _
      fun_prop
    · simp [h,Units.smul_def]
      change DifferentiableAt ℝ (fun P : ι → ι → ℝ => ∏ i,P (σ i) i) _
      fun_prop
  have hline : HasDerivAt (fun t : ℝ => A 0+t • D) D 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const D).const_add (A 0)
  have hdf := hs.hasFDerivAt
  have hdf' : HasFDerivAt f (fderiv ℝ f (A 0)) (A 0+(0:ℝ) • D) := by simpa using hdf
  have hlinear := hdf'.comp_hasDerivAt 0 hline
  have he : fderiv ℝ f (A 0) D = (((A 0)⁻¹*D).trace) := hlinear.unique (by
    simpa [f] using derivada_logdet_recta (A 0) D 0 (by simpa using hi))
  exact he ▸ hdf.comp_hasDerivAt (0:ℝ) hA

theorem derivada_hessiano_torre {n : ℕ} {U : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {d : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i j, HasDerivAt (fun t => U t i j) (d i j) 0) :
    HasDerivAt (fun t => hessianoAjustado (U t)) (cambioHessiano d) 0 := by
  have hb (i j : LineaT n) : HasDerivAt (fun t => masaBloque (U t) i j) (masaBloque d i j) 0 := by
    cases i <;> cases j <;> simp [masaBloque] <;> first | apply hd | exact hasDerivAt_const 0 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : i=j
  · subst j
    have hsum := HasDerivAt.sum (u:=univ) (fun j _ => hb i j)
    have hh := (hsum.add (hb i i)).add_const (mediaSignada n i i)
    convert hh using 1
    · ext t
      simp [hessianoAjustado,Finset.sum_apply]
    · simp [cambioHessiano]
  · simpa [hessianoAjustado,cambioHessiano,diagonal_apply,h] using (hb i j).add_const (mediaSignada n i j)

theorem derivada_normalizador_torre {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n)
    (hs : ∀ i j,p i j≤1/8) (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det)
    (q : ℝ → Matrix (Fin n) (Fin n) ℝ) (h0 : q 0=p)
    (hq : ∀ i j, HasDerivAt (fun t => q t i j) (respuestaWard p (i,j) e) 0) :
    HasDerivAt (fun t => Real.log (hessianoAjustado ((q t).map pesoTorre)).det)
      (∑ i,∑ j,(derivPesoTorre (p i j)*respuestaWard p (i,j) e)*greenCasillas p (i,j) (i,j)) 0 := by
  let d := Matrix.of fun i j => derivPesoTorre (p i j)*respuestaWard p (i,j) e
  have h (i j : Fin n) : HasDerivAt (fun t => pesoTorre (q t i j)) (d i j) 0 := by
    have h' : HasDerivAt pesoTorre (derivPesoTorre (p i j)) (q 0 i j) := by
      rw [h0]; exact (derivadas_insercion (hs i j)).1
    exact h'.comp (0:ℝ) (hq i j)
  have hA := derivada_hessiano_torre (U:=fun t => (q t).map pesoTorre) (d:=d) h
  have hh := derivada_logdet_curva hA (by simpa [h0] using hdet)
  convert hh using 1
  simp only [h0,traza_lineal_hessiano,d,Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp [valorIncidencia,greenCasillas,greenTorre]; ring

end Erdos725.Articulo1
