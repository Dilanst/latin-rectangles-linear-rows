import Erdos725Articulo1.DeltaExacta

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def accionDualTorre {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (z y : Fin n → ℝ) :=
  (sumaCeldas fun i j => Real.log (1-p i j)+2*p i j)-((∑ i, z i)+(∑ j, y j))-2*n

theorem accion_dual_estacionaria {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ)
    (hp : p∈doublyStochastic ℝ (Fin n)) (hs : ∀ i j,p i j<1/2) (z y : Fin n→ℝ)
    (he : ∀ i j,p i j*(1-p i j)=w i j*Real.exp (z i+y j)) :
    accionDualTorre p z y=entropiaTorre w p := by
  rw [entropia_punto_torre w p hp hs z y he]
  simp only [accionDualTorre,sumaCeldas,sum_add_distrib,← mul_sum,(mem_doublyStochastic_iff_sum.mp hp).2.1,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

private theorem suma_fibras_marcadas {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) (r c : Fin (n+1)) :
    sumaCeldas f=f r c+(∑ j, f r (c.succAbove j))+(∑ i, f (r.succAbove i) c)+
      sumaCeldas (fun i j => f (r.succAbove i) (c.succAbove j)) := by
  unfold sumaCeldas
  rw [Fin.sum_univ_succAbove (fun i => ∑ j, f i j) r,Fin.sum_univ_succAbove (f r) c]
  simp_rw [Fin.sum_univ_succAbove (fun j => f (r.succAbove _) j) c]
  rw [sum_add_distrib]
  ring

noncomputable def kappaInsercion (x : ℝ) := -Real.log (1-x)-x

/-- Identidad de acción del menor de una casilla marcada. La diferencia dual se evalúa
en las restricciones de los potenciales del padre y en el punto estacionario del menor. -/
theorem identidad_accion_insercion {n : ℕ} (w p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hp : p∈doublyStochastic ℝ (Fin (n+1))) (hs : ∀ i j,p i j<1/2) (z y : Fin (n+1)→ℝ)
    (he : ∀ i j,p i j*(1-p i j)=w i j*Real.exp (z i+y j))
    (r c : Fin (n+1)) (hmark : 0<p r c)
    (q : Matrix (Fin n) (Fin n) ℝ) (hq : q∈doublyStochastic ℝ (Fin n)) (hsq : ∀ i j,q i j<1/2)
    (z' y' : Fin n→ℝ)
    (heq : ∀ i j,q i j*(1-q i j)=w (r.succAbove i) (c.succAbove j)*Real.exp (z' i+y' j)) :
    let w' := w.submatrix r.succAbove c.succAbove
    let p' := p.submatrix r.succAbove c.succAbove
    let D := accionDualTorre p' (z ∘ r.succAbove) (y ∘ c.succAbove)-accionDualTorre q z' y'
    entropiaTorre w' q-entropiaTorre w p-Real.log (p r c/w r c) =
      (∑ j, kappaInsercion (p r (c.succAbove j)))+(∑ i, kappaInsercion (p (r.succAbove i) c))-D := by
  let w' := w.submatrix r.succAbove c.succAbove
  let p' := p.submatrix r.succAbove c.succAbove
  let ℓ (i j : Fin (n+1)) := Real.log (1-p i j)
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  have hrow := Fin.sum_univ_succAbove (p r) c
  rw [hr] at hrow
  have hcol := Fin.sum_univ_succAbove (fun i => p i c) r
  rw [hc] at hcol
  have hsump := suma_fibras_marcadas p r c
  have htot : sumaCeldas p=(n:ℝ)+1 := by simp [sumaCeldas,hr]
  rw [htot] at hsump
  have hsℓ := suma_fibras_marcadas ℓ r c
  have hz := Fin.sum_univ_succAbove z r
  have hy := Fin.sum_univ_succAbove y c
  have hp1 : 0<1-p r c := by linarith [hs r c]
  have hwm : 0<w r c := pos_of_mul_pos_left ((he r c) ▸ mul_pos hmark hp1) (Real.exp_pos _).le
  have hlog := congrArg Real.log (he r c)
  rw [Real.log_mul hmark.ne' hp1.ne',Real.log_mul hwm.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hlog' : Real.log (p r c/w r c)=z r+y c-ℓ r c := by rw [Real.log_div hmark.ne' hwm.ne']; dsimp [ℓ]; linarith
  dsimp only
  rw [accion_dual_estacionaria w' q hq hsq z' y' heq,entropia_punto_torre w p hp hs z y he,hlog']
  have hdual : accionDualTorre p' (z ∘ r.succAbove) (y ∘ c.succAbove) =
      sumaCeldas (fun i j => ℓ (r.succAbove i) (c.succAbove j))+
        2*sumaCeldas (fun i j => p (r.succAbove i) (c.succAbove j))-
        ((∑ i, z (r.succAbove i))+(∑ j, y (c.succAbove j)))-2*n := by
    simp only [accionDualTorre,sumaCeldas,p',submatrix_apply,ℓ,sum_add_distrib,← mul_sum,Function.comp_apply]
  rw [show accionDualTorre (p.submatrix r.succAbove c.succAbove) _ _=_ from hdual]
  simp only [kappaInsercion,sum_sub_distrib,sum_neg_distrib]
  change _ - (sumaCeldas ℓ-_) - _ = (-(∑ j, ℓ r (c.succAbove j))-_)+(-(∑ i, ℓ (r.succAbove i) c)-_)-_
  linarith only [hrow,hcol,hsump,hsℓ,hz,hy]

private noncomputable def perfilDual (y x : ℝ) :=
  Real.log (1-x)+2*x-y*(Real.log x+Real.log (1-x))

private theorem derivada_perfil (y : ℝ) {x : ℝ} (hx : 0<x) (hu : x<1/2) :
    HasDerivAt (perfilDual y) ((x-y)*(1-2*x)/(x*(1-x))) x := by
  have h1 : 1-x≠0 := by linarith
  have hlog := ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).log h1
  have hh := (hlog.add ((hasDerivAt_id x).const_mul 2)).sub ((((hasDerivAt_id x).log hx.ne').add hlog).const_mul y)
  convert hh using 1
  dsimp
  field_simp [hx.ne',h1]
  ring

private theorem minimo_perfil {x y : ℝ} (hx : 0<x) (hy : 0<y) (hx' : x<1/2) (hy' : y<1/2) :
    perfilDual y y ≤ perfilDual y x := by
  rcases le_total y x with h|h
  · have hd (s : ℝ) (hs : s∈Set.Icc y x) := derivada_perfil y (hy.trans_le hs.1) (hs.2.trans_lt hx')
    have hm : MonotoneOn (perfilDual y) (Set.Icc y x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc y x)
      · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hI : s∈Set.Icc y x := interior_subset hs
        rw [(hd s hI).deriv]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hI.1) (by linarith [hI.2])) (mul_nonneg
          (hy.le.trans hI.1) (by linarith [hI.2]))
    exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have hd (s : ℝ) (hs : s∈Set.Icc x y) := derivada_perfil y (hx.trans_le hs.1) (hs.2.trans_lt hy')
    have hm : AntitoneOn (perfilDual y) (Set.Icc x y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
      · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hI : s∈Set.Icc x y := interior_subset hs
        rw [(hd s hI).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hI.2)
          (by linarith [hI.2])) (mul_nonneg (hx.le.trans hI.1) (by linarith [hI.2]))
    exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

private theorem dual_casilla_minimo {x y w s t : ℝ} (hy : 0≤y) (hx' : x<1/2) (hy' : y<1/2)
    (hs : x*(1-x)=w*Real.exp s) (ht : y*(1-y)=w*Real.exp t) :
    Real.log (1-y)+2*y+y*(s-t)≤Real.log (1-x)+2*x := by
  have h1x : 0<1-x := by linarith
  have h1y : 0<1-y := by linarith
  rcases hy.eq_or_lt with hy0|hy0
  · have hw : w=0 := by simpa [← hy0] using ht.symm
    have hxx : x=0 := (mul_eq_zero.mp (by simpa [hw] using hs)).resolve_right h1x.ne'
    simp [← hy0,hxx]
  · have hw : 0<w := pos_of_mul_pos_left (ht ▸ mul_pos hy0 h1y) (Real.exp_pos _).le
    have hx0 : 0<x := pos_of_mul_pos_left (hs.symm ▸ mul_pos hw (Real.exp_pos _)) h1x.le
    have h1 := congrArg Real.log hs
    have h2 := congrArg Real.log ht
    rw [Real.log_mul hx0.ne' h1x.ne',Real.log_mul hw.ne' (Real.exp_pos _).ne',Real.log_exp] at h1
    rw [Real.log_mul hy0.ne' h1y.ne',Real.log_mul hw.ne' (Real.exp_pos _).ne',Real.log_exp] at h2
    have hmin := minimo_perfil hx0 hy0 hx' hy'
    dsimp only [perfilDual] at hmin
    nlinarith only [hmin,congrArg (fun v : ℝ => y*v) h1,congrArg (fun v : ℝ => y*v) h2]

/-- La diferencia dual de la identidad de acción es siempre no negativa. Las matrices
pueden tener casillas de peso cero. -/
theorem minimo_dual_estacionario {n : ℕ} (w p q : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j,p i j<1/2) (z y z' y' : Fin n→ℝ)
    (hq : q∈doublyStochastic ℝ (Fin n)) (hsq : ∀ i j,q i j<1/2)
    (he : ∀ i j,p i j*(1-p i j)=w i j*Real.exp (z i+y j))
    (heq : ∀ i j,q i j*(1-q i j)=w i j*Real.exp (z' i+y' j)) :
    accionDualTorre q z' y' ≤ accionDualTorre p z y := by
  have hm (i j) := dual_casilla_minimo (nonneg_of_mem_doublyStochastic hq)
    (hs i j) (hsq i j) (he i j) (heq i j)
  have hpot := masa_potenciales hq (fun i => z i-z' i) (fun j => y j-y' j)
  have hd (i j) : z i-z' i+(y j-y' j)=(z i+y j)-(z' i+y' j) := by ring
  simp only [hd,sum_sub_distrib,sumaCeldas] at hpot
  have hall := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => hm i j))
  unfold accionDualTorre sumaCeldas
  simp only [sum_add_distrib] at hall ⊢
  linarith only [hall,hpot]

end Erdos725.Articulo1
