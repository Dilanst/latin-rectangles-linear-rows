import Erdos725Articulo1.GreenMenor

open Finset Matrix
namespace Erdos725.Articulo1

theorem tasas_insercion_positivas {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    0≤constanteGreen C γ ∧ 0≤normaGreenClase C γ ∧ 0≤cotaDefectoGreen C γ ∧
    0≤constanteEstabilidadP C γ ∧ 0≤tasaMenor C γ ∧ 0≤tasaGreenMenor C γ := by
  have h1 : 0≤constanteGreen C γ := by dsimp [constanteGreen]; positivity
  have h2 : 0≤normaGreenClase C γ := by dsimp [normaGreenClase]; positivity
  have h3 : 0≤cotaDefectoGreen C γ := by dsimp [cotaDefectoGreen]; positivity
  have h4 : 0≤constanteEstabilidadP C γ := by dsimp [constanteEstabilidadP]; positivity
  have h5 : 0≤tasaMenor C γ := by dsimp [tasaMenor]; positivity
  exact ⟨h1,h2,h3,h4,h5,by dsimp [tasaGreenMenor,tasaDefectoInversa]; positivity⟩

/-- Estabilidad simultánea de las masas, las entradas de Green y la norma por filas del
hijo estacionario. Los parámetros del umbral son los de la clase del padre. -/
theorem estabilidad_green_marginal {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0≤k → ∀ (w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ), PuntoTorre w p →
      (∀ i j, p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ),
      PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q →
      let N := ((k+1:ℕ):ℝ)
      let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
      (∀ i j, |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤
        (tasaMenor C γ/N)*p (e.1.succAbove i) (e.2.succAbove j)) ∧
      (∀ i j, |greenTorre q i j-greenTorre p (f i) (f j)|≤tasaGreenMenor C γ/N^2) ∧
      (∀ i, ∑ j, |greenTorre q i j|≤2*normaGreenClase C γ) ∧ IsUnit (hessianoAjustado (q.map pesoTorre)).det := by
  let g := constanteGreen C γ
  let S := tasaMenor C γ
  let F := constanteEstabilidadP C γ
  let E := tasaDefectoInversa C γ S
  obtain ⟨hg0,hH,_,hF,hS,_⟩ := tasas_insercion_positivas hC hg
  have hE : 0≤E := by dsimp [E,tasaDefectoInversa]; positivity
  obtain ⟨k₁,hk₁⟩ := estabilidad_marginal_menor hC hg
  obtain ⟨k₂,hk₂⟩ := exists_nat_ge (1+16*C+S+4*E)
  refine ⟨max k₁ k₂,?_⟩
  intro k hk w p hp hm hgap e q hq
  let N := ((k+1:ℕ):ℝ)
  have hnn : 1≤N := by dsimp only [N]; exact_mod_cast (Nat.le_add_left 1 k)
  have hn0 := zero_lt_one.trans_le hnn
  have hb : 1+16*C+S+4*E≤(k:ℝ) := hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans hk)
  have hn : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hS' : 0≤S := hS
  have hs : 16*C≤N := by linarith only [hb,hn,hS',hE]
  have hk0 : 0<k := by
    have h : 0<(k:ℝ) := by linarith only [hb,hC,hS',hE]
    exact_mod_cast h
  obtain ⟨q',_,hu,happrox,_⟩ := hk₁ k ((le_max_left k₁ k₂).trans hk) w p hp hm hgap e
  have heq := hu q hq
  subst q'
  have hge := green_torre_entrada (Nat.zero_lt_succ k) hp.1 hC hg (by linarith) hm hgap
  have hcl (i j : Fin k) : |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤
      (S/N)*p (e.1.succAbove i) (e.2.succAbove j) := by
    let a := p (e.1.succAbove i) (e.2.succAbove j)
    let G := greenCasillas p (e.1.succAbove i,e.2.succAbove j) e
    have hG : |G|≤4*(g/N) := green_casillas_disjuntas hge _ e (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
    have ha : 0≤a := nonneg_of_mem_doublyStochastic hp.1
    have hh : F/N^2≤F/N := div_le_div_of_nonneg_left hF hn0 (by nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hnn)])
    have hc : |q i j-a*(1-G)|≤a*(F/N^2) := happrox i j
    change |q i j-a|≤(S/N)*a
    apply (abs_sub_le _ (a*(1-G)) _).trans
    rw [show a*(1-G)-a= -(a*G) by ring,abs_neg,abs_mul,abs_of_nonneg ha]
    calc
      _ ≤ a*(F/N)+a*(4*(g/N)) := add_le_add (hc.trans (mul_le_mul_of_nonneg_left hh ha)) (mul_le_mul_of_nonneg_left hG ha)
      _ = _ := by change _=((4*g+F)/N)*a; ring
  have hgr := green_menor_desde_marginal hk0 p q e hp.1 hq.1 hC hg hS' hm hgap hcl hs
    (by linarith only [hb,hn,hC,hE]) (by linarith only [hb,hn,hC,hS'])
  exact ⟨hcl,hgr.2.2,hgr.2.1,hgr.1⟩

end Erdos725.Articulo1
