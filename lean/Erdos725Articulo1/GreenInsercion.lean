import Erdos725Articulo1.GreenDiagonal

open Finset Matrix
namespace Erdos725.Articulo1

abbrev LineaT (n : ℕ) := Fin n ⊕ Fin n

noncomputable def greenTorre {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) :=
  (hessianoAjustado (p.map pesoTorre))⁻¹

noncomputable def greenCasillas {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e f : Fin n × Fin n) :=
  let G := greenTorre p
  G (.inl e.1) (.inl f.1) + G (.inl e.1) (.inr f.2) +
    G (.inr e.2) (.inl f.1) + G (.inr e.2) (.inr f.2)

noncomputable def constanteGreen (C γ : ℝ) := (2*C+1)+2*(2*C+1)^2/γ+2*C

private theorem peso_pequeno {x u : ℝ} (hx : 0≤x) (hu : x≤u) (hs : u≤1/8) :
    x≤pesoTorre x ∧ pesoTorre x≤(1+2*u)*x ∧ pesoTorre x≤2*u := by
  have h1 : 0<1-2*x := by linarith
  have he : pesoTorre x=x+x^2/(1-2*x) := by
    unfold pesoTorre
    rw [show x*(1-x)=x*(1-2*x)+x^2 by ring,add_div,mul_div_cancel_right₀ _ h1.ne']
  have hh : x^2/(1-2*x)≤2*u*x := (div_le_iff₀ h1).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hu hx,mul_nonneg (mul_nonneg (by linarith : 0≤u) hx)
      (show 0≤1-4*x by linarith)])
  rw [he]
  constructor
  · linarith [div_nonneg (sq_nonneg x) h1.le]
  · constructor
    · linarith
    · nlinarith only [hh,hu,mul_nonneg hx (show 0≤1-2*u by linarith)]

private theorem datos_pesos {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} (hp : p∈doublyStochastic ℝ (Fin n))
    {u : ℝ} (hu : 0≤u) (hs : u≤1/8) (hm : ∀ i j,p i j≤u) :
    let T := p.map pesoTorre
    (∀ i j, |masaBloque T i j|≤2*u) ∧ (∀ i, 1≤∑ j, masaBloque T i j) ∧
      ∀ i, (∑ j, masaBloque T i j)≤1+2*u := by
  obtain ⟨hpos,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  let T := p.map pesoTorre
  have hwt (i j) := peso_pequeno (hpos i j) (hm i j) hs
  have hlo (i j : LineaT n) : masaBloque p i j ≤ masaBloque T i j := by
    cases i <;> cases j <;> simp [masaBloque,T,(hwt _ _).1]
  have hhi (i j : LineaT n) : masaBloque T i j≤(1+2*u)*masaBloque p i j := by
    cases i <;> cases j <;> simp [masaBloque,T,(hwt _ _).2.1]
  have hsum (i : LineaT n) : ∑ j, masaBloque p i j=1 := by cases i <;> simp [masaBloque,Fintype.sum_sum_type,hr,hc]
  refine ⟨?_,fun i => (hsum i).symm.le.trans (sum_le_sum (fun j _ => hlo i j)),?_⟩
  · intro i j
    have hval (a b) : |pesoTorre (p a b)|≤2*u := by
      rw [abs_of_nonneg ((hpos a b).trans (hwt a b).1)]
      exact (hwt a b).2.2
    cases i <;> cases j <;> simp [masaBloque,hval,hu]
  · intro i
    calc
      _ ≤ ∑ j, (1+2*u)*masaBloque p i j := sum_le_sum fun j _ => hhi i j
      _ = _ := by rw [← mul_sum,hsum,mul_one]

/-- Green de la clase estacionaria: estimación uniforme por entradas alrededor de la identidad.
Las dos hipótesis cuantitativas son la masa máxima y la brecha de la forma de incidencia. -/
theorem green_torre_entrada {n : ℕ} (hn : 0<n) {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin n)) {C γ : ℝ} (hC : 0≤C) (hg : 0<γ)
    (hsize : 8*C≤n) (hm : ∀ i j, p i j≤C/n)
    (hgap : ∀ z, γ*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (i j : LineaT n) :
    |greenTorre p i j-(1 : Matrix (LineaT n) (LineaT n) ℝ) i j| ≤ constanteGreen C γ/n := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  let T := p.map pesoTorre
  let A := hessianoAjustado T
  let m (a : LineaT n) := ∑ b, masaBloque T a b
  let W := masaBloque T+mediaSignada n
  obtain ⟨hT,hlo,hhi⟩ := datos_pesos hp (div_nonneg hC hn0.le) ((div_le_iff₀ hn0).mpr (by linarith)) hm
  have hdec : A=diagonal m+W := by dsimp [A,W,m,hessianoAjustado]; abel
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha T hg hgap).ne'
  have hab (a : LineaT n) : |signoLinea a|=1 := by cases a <;> norm_num [signoLinea]
  have hw (a b : LineaT n) : |W a b|≤(2*C+1)/n := by
    have hh : |mediaSignada n a b| = 1/(2*n) := by
      simp [mediaSignada,abs_div,abs_mul,hab,abs_of_nonneg hn0.le]
    change |masaBloque T a b+mediaSignada n a b|≤_
    refine (abs_add_le _ _).trans ?_
    rw [hh]
    calc
      _ ≤ 2*(C/n)+1/(2*n) := add_le_add (hT a b) le_rfl
      _ ≤ _ := by field_simp; linarith
  have he := entrada_green_diagonal A W m hdec hdet hg hgap hlo hw i j
  have herr : |(1 : Matrix (LineaT n) (LineaT n) ℝ) i j/m i-(1 : Matrix (LineaT n) (LineaT n) ℝ) i j|≤2*C/n := by
    by_cases hij : i=j
    · subst j
      simp only [Matrix.one_apply_eq]
      have hmi : 0 < m i := by linarith [hlo i]
      have h1 : 1/m i≤1 := (div_le_one hmi).mpr (hlo i)
      rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      have hh : 1-1/m i ≤ m i-1 := by field_simp; nlinarith only [sq_nonneg (m i-1)]
      have hmass : m i ≤ 1+2*(C/n) := hhi i
      rw [mul_div_assoc]
      linarith only [hh,hmass]
    · simp [hij]; positivity
  change |A⁻¹ i j-(1 : Matrix (LineaT n) (LineaT n) ℝ) i j|≤_
  refine (abs_sub_le _ ((1 : Matrix (LineaT n) (LineaT n) ℝ) i j/m i) _).trans ((add_le_add he herr).trans ?_)
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,constanteGreen]
  apply le_of_eq
  field_simp
  ring

theorem green_casillas_disjuntas {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (he : ∀ i j, |greenTorre p i j-(1 : Matrix (LineaT n) (LineaT n) ℝ) i j|≤a)
    (e f : Fin n × Fin n) (hr : e.1≠f.1) (hc : e.2≠f.2) : |greenCasillas p e f|≤4*a := by
  have h (i j : LineaT n) (hij : i≠j) : |greenTorre p i j|≤a := by simpa [Matrix.one_apply,hij] using he i j
  have ht (x y z w : ℝ) : |x+y+z+w| ≤ |x|+|y|+|z|+|w| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  apply (ht _ _ _ _).trans
  linarith only [h (.inl e.1) (.inl f.1) (by simpa),h (.inr e.2) (.inr f.2) (by simpa),
    h (.inl e.1) (.inr f.2) (by simp),h (.inr e.2) (.inl f.1) (by simp)]

end Erdos725.Articulo1
