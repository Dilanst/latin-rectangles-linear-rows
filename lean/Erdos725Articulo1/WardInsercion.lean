import Erdos725Articulo1.GreenInsercion

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def derivPesoTorre (x : ℝ) := (1-2*x+2*x^2)/(1-2*x)^2
noncomputable def derivLogTorre (x : ℝ) := -2*x/((1-2*x)*(1-x))

theorem derivadas_insercion {x : ℝ} (hx : x≤1/8) :
    HasDerivAt pesoTorre (derivPesoTorre x) x ∧
    HasDerivAt (fun t : ℝ => Real.log (1-2*t)-2*Real.log (1-t)) (derivLogTorre x) x := by
  have h1 : 1-2*x≠0 := by linarith
  have h2 : 1-x≠0 := by linarith
  constructor
  · unfold pesoTorre derivPesoTorre
    convert (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).div
      ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)) h1) using 1
    simp
    ring
  · unfold derivLogTorre
    convert ((((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).log h1).sub
      ((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).log h2).const_mul 2)) using 1
    simp
    field_simp [h1,h2]
    ring

noncomputable def errorWard {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n) :=
  derivLogTorre (p e.1 e.2) + derivPesoTorre (p e.1 e.2)*greenCasillas p e e-2

noncomputable def correccionWard {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n) :=
  (1-p e.1 e.2)/(2*(1-2*p e.1 e.2)) *
    ((∑ i, ∑ j, pesoTorre (p i j)*errorWard p (i,j)*greenCasillas p e (i,j))-errorWard p e)

private theorem cota_epsilon {x d a : ℝ} (hx : 0≤x) (hs : x≤1/8) (hd : |d-2|≤a) :
    |derivLogTorre x+derivPesoTorre x*d-2| ≤ 12*x+2*a := by
  have h1 : 0<1-2*x := by linarith
  have h2 : 0<1-x := by linarith
  have hL : |derivLogTorre x|≤4*x := by
    unfold derivLogTorre
    rw [abs_div,abs_of_nonpos (by linarith : -2*x≤0),abs_of_pos (mul_pos h1 h2),div_le_iff₀ (mul_pos h1 h2)]
    nlinarith only [mul_nonneg hx (show 0≤1-6*x by linarith),pow_nonneg hx 3]
  have hD : derivPesoTorre x-1=2*x*(1-x)/(1-2*x)^2 := by
    unfold derivPesoTorre
    field_simp [h1.ne']
    ring
  have hD0 : 0≤derivPesoTorre x-1 := by rw [hD]; positivity
  have hD1 : derivPesoTorre x-1≤4*x := by
    rw [hD,div_le_iff₀ (sq_pos_of_pos h1)]
    nlinarith only [mul_nonneg hx (show 0≤2-14*x by linarith),pow_nonneg hx 3]
  have hD2 : |derivPesoTorre x|≤2 := by rw [abs_of_nonneg (by linarith : 0≤derivPesoTorre x)]; linarith
  rw [show derivLogTorre x+derivPesoTorre x*d-2=derivLogTorre x+
    (derivPesoTorre x*(d-2))+2*(derivPesoTorre x-1) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hD0,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul hD2 hd (abs_nonneg _) (by norm_num : (0:ℝ)≤2),hD1,hL]

noncomputable def coincidencias {n : ℕ} (e f : Fin n × Fin n) : ℝ :=
  (if e.1=f.1 then 1 else 0)+(if e.2=f.2 then 1 else 0)

theorem green_casillas_coincidencias {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hg : ∀ i j, |greenTorre p i j-(1 : Matrix (LineaT n) (LineaT n) ℝ) i j|≤a)
    (e f : Fin n × Fin n) : |greenCasillas p e f-coincidencias e f|≤4*a := by
  let G := greenTorre p
  have hr := hg (.inl e.1) (.inl f.1)
  have hv := hg (.inr e.2) (.inr f.2)
  have hc := hg (.inl e.1) (.inr f.2)
  have ht := hg (.inr e.2) (.inl f.1)
  simp only [Matrix.one_apply,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,sub_zero] at hr hv hc ht
  rw [abs_le] at hr hv hc ht ⊢
  dsimp only [greenCasillas,coincidencias]
  constructor <;> linarith only [hr.1,hv.1,hc.1,ht.1,hr.2,hv.2,hc.2,ht.2]

theorem cota_error_ward {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} {u a : ℝ}
    (hp : ∀ i j, 0≤p i j) (hu : ∀ i j, p i j≤u) (hs : u≤1/8)
    (hg : ∀ i j, |greenTorre p i j-(1 : Matrix (LineaT n) (LineaT n) ℝ) i j|≤a)
    (e : Fin n × Fin n) : |errorWard p e|≤12*u+8*a := by
  have hd : |greenCasillas p e e-2|≤4*a := by convert green_casillas_coincidencias hg e e using 1; norm_num [coincidencias]
  exact (cota_epsilon (hp _ _) ((hu _ _).trans hs) hd).trans (by linarith [hu e.1 e.2])

/-- Cota de la corrección explícita de Ward de la inserción, uniforme sobre todas las casillas. -/
theorem cota_correccion_ward {n : ℕ} (hn : 0<n) {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin n)) {C γ : ℝ} (hC : 0≤C) (hγ : 0<γ)
    (hsize : 8*C≤n) (hm : ∀ i j, p i j≤C/n)
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (e : Fin n × Fin n) :
    let g := constanteGreen C γ
    |correccionWard p e|≤(12*C+8*g)*(4*C+8*C*g+1)/n := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  let u := C/(n:ℝ)
  let g := constanteGreen C γ
  let a := g/(n:ℝ)
  let E := 12*u+8*a
  have hu : 0≤u := div_nonneg hC hn0.le
  have hs : u≤1/8 := (div_le_iff₀ hn0).mpr (by linarith)
  have hg : 0≤g := by dsimp [g,constanteGreen]; positivity
  have ha : 0≤a := div_nonneg hg hn0.le
  have hE : 0≤E := by dsimp [E]; positivity
  have hpos := (mem_doublyStochastic_iff_sum.mp hp).1
  have hgreen := green_torre_entrada hn hp hC hγ hsize hm hgap
  have herror (f) : |errorWard p f|≤E := cota_error_ward hpos hm hs hgreen f
  have hwt (i j) : |pesoTorre (p i j)|≤2*u := by
    have hx := hpos i j
    have hp8 := (hm i j).trans hs
    have hd : 0<1-2*p i j := by linarith
    rw [abs_of_nonneg (hx.trans (pesos_torre_ge (by linarith))),pesoTorre,div_le_iff₀ hd]
    nlinarith only [hm i j,mul_nonneg hu (show 0≤1-4*p i j by linarith),sq_nonneg (p i j)]
  have hgreen' (f : Fin n × Fin n) : |greenCasillas p e f|≤coincidencias e f+4*a := by
    have hle := green_casillas_coincidencias hgreen e f
    have hc : 0≤coincidencias e f := by unfold coincidencias; split <;> split <;> norm_num
    rw [abs_le] at hle ⊢
    constructor <;> linarith only [hle.1,hle.2,hc]
  have hsum : ∑ i, ∑ j, (coincidencias e (i,j)+4*a) = 2*(n:ℝ)+(n:ℝ)^2*(4*a) := by
    have hi (i : Fin n) : (∑ _ : Fin n, (if e.1=i then 1 else 0 : ℝ)) = if e.1=i then (n:ℝ) else 0 := by
      by_cases h : e.1=i <;> simp [h]
    simp only [coincidencias,sum_add_distrib,hi]
    simp
    ring
  have ht (i j) : |pesoTorre (p i j)*errorWard p (i,j)*greenCasillas p e (i,j)| ≤
      (2*u*E)*(coincidencias e (i,j)+4*a) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hwt _ _) (herror _) (abs_nonneg _) (by positivity)) (hgreen' _)
      (abs_nonneg _) (by positivity)
  have htotal : |∑ i, ∑ j, pesoTorre (p i j)*errorWard p (i,j)*greenCasillas p e (i,j)| ≤
      2*u*E*(2*(n:ℝ)+(n:ℝ)^2*(4*a)) := by
    rw [← hsum,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ht i j)
  have hpe := (hm e.1 e.2).trans hs
  have hfac : |(1-p e.1 e.2)/(2*(1-2*p e.1 e.2))|≤1 := by
    have hb : 0<2*(1-2*p e.1 e.2) := by linarith
    rw [abs_of_nonneg (div_nonneg (by linarith) hb.le),div_le_one hb]
    linarith
  unfold correccionWard
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right hfac (abs_nonneg _)).trans
  rw [one_mul]
  apply (abs_sub _ _).trans
  apply (add_le_add htotal (herror e)).trans
  dsimp only [E,u,a,g]
  apply le_of_eq
  field_simp
  ring

end Erdos725.Articulo1
