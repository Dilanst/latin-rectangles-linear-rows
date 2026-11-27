import Erdos725Articulo1.PrimerOrdenSchur

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

theorem entrada_le_norma_euclidea {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (i j : ι) : |A i j|≤‖A‖ := by
  let e : ι → ℝ := fun k => if k=j then 1 else 0
  let v := (EuclideanSpace.equiv ι ℝ).symm e
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (Matrix.l2_opNorm_mulVec A v)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  simp only [Real.norm_eq_abs,sq_abs] at h
  change (∑ t,(A *ᵥ e) t^2)≤‖A‖^2*(∑ t,e t^2) at h
  have he (t : ι) : (A *ᵥ e) t=A t j := by simp [e,mulVec,dotProduct,mul_ite]
  simp [he,e,ite_pow] at h
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  exact (single_le_sum (f:=fun t => (A t j)^2) (fun t _ => sq_nonneg _) (mem_univ i)).trans h

private theorem cotas_peso_marcado {x u : ℝ} (hx : 0≤x) (h : x≤u) (hu : u≤1/16) :
    x≤pesoTorre x ∧ |pesoTorre x|≤2*u := by
  have h1 : 0<1-2*x := by linarith
  have hl := pesos_torre_ge (show x<1/2 by linarith)
  refine ⟨hl,?_⟩
  rw [abs_of_nonneg (hx.trans hl)]
  apply (div_le_iff₀ h1).mpr
  nlinarith only [h,mul_le_mul_of_nonneg_left (show x≤1/4 by linarith) (hx.trans h),sq_nonneg x]

/-- Cota por entrada de Q_J con los dos índices eliminados. -/
theorem cota_correccion_schur {n : ℕ} (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hp : p∈doublyStochastic ℝ (Fin (n+1))) (r c : Fin (n+1)) {u : ℝ}
    (hu : u≤1/16) (hm : ∀ i j, p i j≤u) (a b : LineaT n) :
    |correccionSchur (p.map pesoTorre) r c a b|≤32*u^2 := by
  let D := p.map pesoTorre
  let A := bloqueMarcado D r c
  let T := operadorIncidencia D
  let i := indiceRetenido r c
  let j := indiceMarcado r c
  let B := T.submatrix j i
  let C := T.submatrix i j
  obtain ⟨h0,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  have hu0 := (h0 r c).trans (hm r c)
  have hw (a b : Fin (n+1)) := cotas_peso_marcado (h0 a b) (hm a b) hu
  have hBC (s : Bool) (t : LineaT n) : |B s t|≤2*u := by
    cases s <;> cases t <;> simp [B,T,j,i,indiceMarcado,indiceRetenido,operadorIncidencia,masaBloque,
      Fin.ne_succAbove,D,(hw _ _).2,hu0]
  have hCB (s : LineaT n) (t : Bool) : |C s t|≤2*u := by
    have hsym : C s t=B t s := congrArg (fun X : Matrix (LineaT (n+1)) _ ℝ => X (j t) (i s)) (simetria_operador_incidencia D)
    rw [hsym]; exact hBC t s
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (bloque_marcado_pos hp (fun a b => (hm a b).trans_lt (by linarith)) r c ((hm r c).trans (by linarith))).ne'
  have hrow : 1≤∑ j, D r j := (hr r) ▸ sum_le_sum (s:=univ) (fun j _ => (hw r j).1)
  have hcol : 1≤∑ i, D i c := (hc c) ▸ sum_le_sum (s:=univ) (fun i _ => (hw i c).1)
  have ht0 : 0≤D r c := (h0 r c).trans (hw r c).1
  have ht1 : D r c≤1/2 := (le_abs_self _).trans ((hw r c).2.trans (by linarith))
  have hgap (z : Bool → ℝ) : (1/2)*(∑ t, z t^2)≤formaLineas A z := by
    obtain ⟨ha,hb,hc,hd⟩ := entradas_bloque_marcado D r c
    simp only [formaLineas,Fintype.sum_bool,A,ha,hb,hc,hd]
    nlinarith only [mul_le_mul_of_nonneg_right hrow (sq_nonneg (z false)),mul_le_mul_of_nonneg_right hcol (sq_nonneg (z true)),
      mul_nonneg ht0 (sq_nonneg (z false+z true)),mul_le_mul_of_nonneg_right ht1 (sq_nonneg (z false)),
      mul_le_mul_of_nonneg_right ht1 (sq_nonneg (z true))]
  have hinv : ‖A⁻¹‖≤2 := (norma_inversa_de_energia A hunit (by norm_num : (0:ℝ)<1/2) hgap).trans_eq (by norm_num)
  have h2 (x y : Bool) : |C a x*A⁻¹ x y*B y b|≤8*u^2 := by
    simp only [abs_mul]
    calc
      _ ≤ (2*u*2)*(2*u) := mul_le_mul (mul_le_mul (hCB a x) ((entrada_le_norma_euclidea _ _ _).trans hinv)
        (abs_nonneg _) (by positivity)) (hBC y b) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  change |((C*A⁻¹)*B) a b|≤_
  simp only [mul_apply,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y : Bool, ∑ x : Bool, |C a x*A⁻¹ x y*B y b| := sum_le_sum fun y _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Bool, ∑ _x : Bool, 8*u^2 := sum_le_sum fun y _ => sum_le_sum fun x _ => h2 x y
    _ = _ := by simp; ring

end Erdos725.Articulo1

