import Erdos725Articulo1.H8Estabilidad
import Erdos725Articulo1.BrechaMenor
import Erdos725Articulo1.ParPredictor
import Erdos725Articulo1.ParticionWardH7

open Finset Matrix
namespace Erdos725.Articulo1

def InsercionSimpleUniforme (C γ : ℝ) : Prop :=
  ∃ K : ℕ, ∃ R D : ℝ, 0≤R ∧ 0≤D ∧ ∀ k : ℕ, K≤k → ∀ w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
    PuntoTorre w p → (∀ i j, p i j≤C/(k+1:ℕ)) →
    (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
    ∀ (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ), 0<w e.1 e.2 →
    PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q → ∃ r : ℝ,
    factorPredictor (w e.1 e.2) w p (w.submatrix e.1.succAbove e.2.succAbove) q=
      p e.1 e.2*(1+correccionWard p e)*Real.exp r ∧ |r|≤R/((k+1:ℕ):ℝ)^2 ∧
      |correccionWard p e|≤D/(k+1:ℕ)

def InsercionDobleUniforme (C γ : ℝ) : Prop :=
  ∃ K : ℕ, ∃ D : ℝ, 0≤D ∧ ∀ k : ℕ, K≤k → ∀ w p : Matrix (Fin (k+2)) (Fin (k+2)) ℝ,
    PuntoTorre w p → (∀ i j, p i j≤C/(k+2:ℕ)) →
    (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
    ∀ (e : Fin (k+2) × Fin (k+2)) (a : Fin (k+1) × Fin (k+1)),
    let f := retenida e a
    let v := w.submatrix e.1.succAbove e.2.succAbove
    let u := v.submatrix a.1.succAbove a.2.succAbove
    ∃ z : Matrix (Fin k) (Fin k) ℝ, PuntoTorre u z ∧
      |factorPredictor (valorSitio w e*valorSitio w f) w p u z-
        valorSitio p e*valorSitio p f*(1-greenCasillas p e f+correccionWard p e+correccionWard p f)|≤
        D/((k+2:ℕ):ℝ)^4

theorem soporte_punto {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) (hp : PuntoTorre w p)
    (a : Fin n × Fin n) : (0<valorSitio w a ↔ 0<valorSitio p a) ∧ (¬0<valorSitio w a →
    valorSitio w a=0 ∧ valorSitio p a=0) := by
  obtain ⟨hds,hm,x,y,he⟩ := hp
  let s := valorSitio p a
  let t := valorSitio w a
  let E := Real.exp (x a.1+y a.2)
  have hE : 0<E := Real.exp_pos _
  have h0 : 0≤s := nonneg_of_mem_doublyStochastic hds
  have h1 : 0<1-s := by change 0<1-p a.1 a.2; linarith [hm a.1 a.2]
  have h : s*(1-s)=t*E := he a.1 a.2
  have hpos : 0<t ↔ 0<s := by
    rw [← mul_pos_iff_of_pos_right hE,← h,mul_pos_iff_of_pos_right h1]
  refine ⟨hpos,?_⟩
  intro hn
  have hs : s=0 := le_antisymm (le_of_not_gt (mt hpos.mpr hn)) h0
  rw [hs,zero_mul] at h
  exact ⟨(mul_eq_zero.mp h.symm).resolve_right hE.ne',hs⟩

theorem composicion_fisica_H8 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ)
    (h₁ : InsercionSimpleUniforme C γ) (h₂ : InsercionSimpleUniforme (2*C) (γ/2)) :
    InsercionDobleUniforme C γ := by
  obtain ⟨K₁,R,D,hR,hD,hfirst⟩ := h₁
  obtain ⟨K₂,R',_,hR',_,hsecond⟩ := h₂
  obtain ⟨K₃,hchild⟩ := clase_hijo_estacionario hC hg
  obtain ⟨K₄,hminor⟩ := estabilidad_marginal_menor hC hg
  obtain ⟨K₅,hdouble⟩ := estabilidad_marginal_menor (C:=2*C) (γ:=γ/2) (by positivity) (by positivity)
  obtain ⟨K₆,L,hL,hwc⟩ := estabilidad_correccion_menor hC hg
  let g := constanteGreen C γ
  let F := constanteEstabilidadP C γ
  let U := (12*C+8*g)*(4*C+8*C*g+1)
  have hg0 : 0≤g := (tasas_insercion_positivas hC hg).1
  have hF : 0≤F := (tasas_insercion_positivas hC hg).2.2.2.1
  have hU : 0≤U := by dsimp [U]; positivity
  let B := 1+8*C+4*g+F+U+D+L+R+4*R'
  have hB : B=1+8*C+4*g+F+U+D+L+R+4*R' := rfl
  have hB1 : 1≤B := by linarith
  obtain ⟨K₇,hsize⟩ := exists_nat_ge (2*B)
  refine ⟨K₁+K₂+K₃+K₄+K₅+K₆+K₇,200*B^4,by positivity,?_⟩
  intro k hk w p hp hm hgap e a
  let n := k+1
  let N := ((k+2:ℕ):ℝ)
  let f := retenida e a
  let v := w.submatrix e.1.succAbove e.2.succAbove
  let u := v.submatrix a.1.succAbove a.2.succAbove
  have hn : 0<(n:ℝ) := by dsimp [n]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hs : 2*B≤N := hsize.trans (by dsimp [N]; exact_mod_cast (show K₇≤k+2 by omega))
  have down {x : ℝ} (h : x≤B) : x/N≤B/N := div_le_div_of_nonneg_right h hN.le
  have down2 {x : ℝ} (h : x≤B) : x/N^2≤B/N^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
  obtain ⟨q,hq,_,happrox,_⟩ := hminor n (by dsimp [n]; omega) w p hp hm hgap e
  obtain ⟨hmq,hgq⟩ := hchild n (by dsimp [n]; omega) w p hp hm hgap e q hq
  obtain ⟨z,hz,_⟩ := hdouble k (by omega) v q hq hmq hgq a
  refine ⟨z,hz,?_⟩
  change |factorPredictor (valorSitio w e*valorSitio w f) w p u z-
    valorSitio p e*valorSitio p f*(1-greenCasillas p e f+correccionWard p e+correccionWard p f)|≤200*B^4/N^4
  by_cases he : 0<valorSitio w e
  · by_cases hf : 0<valorSitio w f
    · obtain ⟨r,hr,hr',hce⟩ := hfirst n (by dsimp [n]; omega) w p hp hm hgap e q he hq
      obtain ⟨r',hsr,hsr',_⟩ := hsecond k (by omega) v q hq hmq hgq a z hf hz
      have hpf := (soporte_punto w p hp f).1.mp hf
      have hs8 : 8*C≤N := by linarith
      have hgp := green_torre_entrada (Nat.zero_lt_succ n) hp.1 hC hg hs8 hm hgap
      have hG : |greenCasillas p f e|≤4*(g/N) :=
        green_casillas_disjuntas hgp f e (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
      have hgc : |greenCasillas p e f|≤B/N := by
        rw [green_casillas_simetrica_H7 p e f]
        exact hG.trans ((by ring : 4*(g/N)=4*g/N).le.trans (down (by linarith)))
      have hx : |valorSitio q a/valorSitio p f-(1-greenCasillas p e f)|≤B/N^2 := by
        rw [green_casillas_simetrica_H7 p e f,
          show valorSitio q a/valorSitio p f-(1-greenCasillas p f e)=
            (valorSitio q a-valorSitio p f*(1-greenCasillas p f e))/valorSitio p f by
              field_simp,abs_div,abs_of_pos hpf,div_le_iff₀ hpf]
        have h := happrox a.1 a.2
        change |valorSitio q a-valorSitio p f*(1-greenCasillas p f e)|≤valorSitio p f*(F/N^2) at h
        exact h.trans ((mul_le_mul_of_nonneg_left (down2 (by linarith)) hpf.le).trans_eq (mul_comm _ _))
      have hc := cota_correccion_ward (Nat.zero_lt_succ n) hp.1 hC hg hs8 hm hgap f
      have hy := hwc n (by dsimp [n]; omega) w p hp hm hgap e q hq a
      have hsr'' : |r'|≤4*R'/N^2 := by
        apply hsr'.trans
        rw [div_le_div_iff₀ (sq_pos_of_pos hn) (sq_pos_of_pos hN)]
        have hsmall : N≤2*(n:ℝ) := by dsimp [N,n]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
        have hsq := sq_le_sq₀ hN.le (by positivity : 0≤2*(n:ℝ))
        nlinarith only [mul_le_mul_of_nonneg_left (hsq.mpr hsmall) hR']
      exact par_predictor_de_estabilidad w p v q u z e f a B hB1 hs
        (nonneg_of_mem_doublyStochastic hp.1) hpf ((hm _ _).trans (down (by linarith)))
        ((hm _ _).trans (down (by linarith))) rfl hr hsr (hce.trans (down (by linarith)))
        (hc.trans (down (x:=U) (by linarith))) hgc hx (hy.trans (down2 (by linarith)))
        (hr'.trans (down2 (by linarith))) (hsr''.trans (down2 (by linarith)))
    · obtain ⟨hw,hp'⟩ := (soporte_punto w p hp f).2 hf
      simp [hw,hp',factorPredictor]
      positivity
  · obtain ⟨hw,hp'⟩ := (soporte_punto w p hp e).2 he
    simp [hw,hp',factorPredictor]
    positivity

end Erdos725.Articulo1
