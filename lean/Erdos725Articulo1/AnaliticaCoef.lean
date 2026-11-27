import Erdos725Articulo1.RegularidadPrefactor
import Erdos725Articulo1.FactorizacionFormal

open Finset Matrix

namespace Erdos725.Articulo1

private theorem dif_det_entradas {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℂ → Matrix ι ι ℂ) {z : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) z) :
    DifferentiableAt ℂ (fun t => (A t).det) z := by
  simp_rw [det_apply']
  apply DifferentiableAt.fun_sum
  intro s _
  apply DifferentiableAt.const_mul
  convert DifferentiableAt.finset_prod (u:=univ) (f:=fun i t => A t (s i) i) (fun i _ => h _ i) using 1
  ext t
  simp

private theorem dif_adjunta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℂ → Matrix ι ι ℂ) {z : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) z) (i j : ι) :
    DifferentiableAt ℂ (fun t => (A t).adjugate i j) z := by
  simp_rw [adjugate_apply]
  apply dif_det_entradas
  intro l m
  by_cases he : l=j
  · subst l
    simp [Matrix.updateRow]
  · simpa [Matrix.updateRow,he] using h l m

noncomputable def coefFisico {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : ℂ :=
  let P := z • (Propagador.simetrico D).map Complex.ofRealHom
  Propagador.primerOrden (P*(1+P)⁻¹)

/-- Holomorfía del coeficiente de primer orden en todo punto de determinante no nulo. -/
theorem dif_coefFisico {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) {z : ℂ}
    (h : (1+z • (Propagador.simetrico D).map Complex.ofRealHom).det≠0) :
    DifferentiableAt ℂ (coefFisico D) z := by
  let B := (Propagador.simetrico D).map Complex.ofRealHom
  let A (t : ℂ) := 1+t • B
  have hi (i j) : DifferentiableAt ℂ (fun t => A t i j) z := by
    change DifferentiableAt ℂ (fun t => (1 : Matrix _ _ ℂ) i j+t*B i j) z
    fun_prop
  have hd := (dif_det_entradas A hi).inv h
  have hI (i j) : DifferentiableAt ℂ (fun t => (A t)⁻¹ i j) z := by
    simpa only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using
      hd.mul (dif_adjunta A hi i j)
  let C (t : ℂ) := (t • B)*(A t)⁻¹
  have hc (i j) : DifferentiableAt ℂ (fun t => C t i j) z := by
    change DifferentiableAt ℂ (fun t => ∑ a, (t*B i a)*((A t)⁻¹ a j)) z
    exact DifferentiableAt.fun_sum (fun a _ => (differentiableAt_id.mul_const (B i a)).mul (hI a j))
  change DifferentiableAt ℂ (fun t => Propagador.primerOrden (C t)) z
  unfold Propagador.primerOrden
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.add
  · exact (DifferentiableAt.fun_sum (fun i _ => (hc i i).pow 2)).const_mul _
  · apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro j _
    exact ((((hc i i).mul (hc i j)).mul (hc j j)).div_const _).add (((hc i j).pow 3).div_const _)

theorem nucleo_real_a_complejo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (s : ℝ) :
    let P := s • B
    let Z := (s:ℂ) • B.map Complex.ofRealHom
    Z * (1+Z)⁻¹ = (P*(1+P)⁻¹).map Complex.ofRealHom := by
  let h := Complex.ofRealHom
  have hs : (s • B).map h=(s:ℂ) • B.map h := by ext i j; simp [h]
  dsimp only
  have hi : ((1+s • B)⁻¹).map h = ((1+s • B).map h)⁻¹ := by
    let G := 1+s • B
    change (G⁻¹).map h = (h.mapMatrix G)⁻¹
    rw [Matrix.inv_def,Matrix.inv_def,← h.map_det,← h.map_adjugate]
    ext i j
    simp [Ring.inverse_eq_inv]
  have hsum : (1+s • B).map h = 1+(s:ℂ) • B.map h := by
    rw [← hs]
    rw [Matrix.map_add _ (map_add h),Matrix.map_one _ (map_zero h) (map_one h)]
  rw [Matrix.map_mul,show ((1+s • B)⁻¹).map Complex.ofRealHom = _ from hi,hsum,hs]

theorem coefFisico_real {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    let P := s • Propagador.simetrico D
    let C := P*(1+P)⁻¹
    coefFisico D (s:ℂ) = (((n:ℝ)*((-(3/4:ℝ))*(∑ a, C a a^2)+
      ∑ a : Fin n ⊕ Fin n, ∑ t : Fin n ⊕ Fin n, (C a a*C a t*C t t/2+C a t^3/3)):ℝ):ℂ) := by
  dsimp only
  dsimp only [coefFisico]
  rw [nucleo_real_a_complejo]
  simp [Propagador.primerOrden]

end Erdos725.Articulo1
