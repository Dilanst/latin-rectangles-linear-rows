import Erdos725Articulo1.InsercionFisicaH8
import Erdos725Articulo1.ClaseFinaMenor

open Finset Matrix

namespace Erdos725.Articulo1

theorem par_predictor_ponderado {n m k : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ)
    (v q : Matrix (Fin m) (Fin m) ℝ) (u z : Matrix (Fin k) (Fin k) ℝ)
    (e f : Fin n × Fin n) (f' : Fin m × Fin m) (C : ℝ) (hC : 1≤C) (hs : 2*C≤n)
    (hp : 0≤p e.1 e.2) (hf : 0<p f.1 f.2)
    (hw : v f'.1 f'.2=w f.1 f.2) {r r' : ℝ}
    (hfirst : factorPredictor (w e.1 e.2) w p v q=p e.1 e.2*(1+correccionWard p e)*Real.exp r)
    (hsecond : factorPredictor (v f'.1 f'.2) v q u z=q f'.1 f'.2*(1+correccionWard q f')*Real.exp r')
    (ha : |correccionWard p e|≤C/n) (hb : |correccionWard p f|≤C/n) (hg : |greenCasillas p e f|≤C/n)
    (hx : |q f'.1 f'.2/p f.1 f.2-(1-greenCasillas p e f)|≤C/(n:ℝ)^2)
    (hy : |correccionWard q f'-correccionWard p f|≤C/(n:ℝ)^2) (hr : |r|≤C/(n:ℝ)^2) (hr' : |r'|≤C/(n:ℝ)^2) :
    |factorPredictor (w e.1 e.2*w f.1 f.2) w p u z-
      p e.1 e.2*p f.1 f.2*(1-greenCasillas p e f+correccionWard p e+correccionWard p f)| ≤
      (p e.1 e.2*p f.1 f.2)*(200*C^2/(n:ℝ)^2) := by
  have hn : 0<(n:ℝ) := by linarith
  let t := 2*C/(n:ℝ)
  have ht : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := (div_le_one hn).mpr hs
  have hsmall : C/n≤t := div_le_div_of_nonneg_right (by linarith) hn.le
  have hsq : 2*(C/(n:ℝ)^2)≤t^2 := by
    dsimp [t]
    rw [div_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg (by linarith : 0≤C) (show 0≤C-1 by linarith)]
  let g := greenCasillas p e f
  let x := q f'.1 f'.2/p f.1 f.2-(1-g)
  let y := correccionWard q f'-correccionWard p f
  have hq : q f'.1 f'.2=p f.1 f.2*(1-g+x) := by dsimp [x]; field_simp; ring
  have herr := error_producto_insercion ht ht1 (ha.trans hsmall) (hb.trans hsmall) (hg.trans hsmall)
    (x:=x) (y:=y) (r:=r+r')
    (hx.trans (by linarith only [hsq,div_nonneg (show 0≤C by linarith) (sq_nonneg (n:ℝ))]))
    (hy.trans (by linarith only [hsq,div_nonneg (show 0≤C by linarith) (sq_nonneg (n:ℝ))]))
    ((abs_add_le _ _).trans (by linarith only [hsq,hr,hr']))
  have hpred := dos_factores_predictor (w e.1 e.2) (w f.1 f.2) w p v q u z
  rw [← hw,hfirst,hsecond,hq] at hpred
  rw [hw] at hpred
  rw [hpred,show 1+correccionWard q f'=1+correccionWard p f+y by dsimp [y]; ring]
  change |_ - p e.1 e.2*p f.1 f.2*(1-g+correccionWard p e+correccionWard p f)|≤_
  rw [show p e.1 e.2*(1+correccionWard p e)*Real.exp r*(p f.1 f.2*(1-g+x)*(1+correccionWard p f+y)*Real.exp r')=
    p e.1 e.2*p f.1 f.2*((1+correccionWard p e)*(1-g+x)*(1+correccionWard p f+y)*Real.exp (r+r'))
    by rw [Real.exp_add]; ring,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hp hf.le)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hf.le)
  apply herr.trans_eq
  dsimp only [t]
  ring

def InsercionDoblePonderada (C γ : ℝ) : Prop :=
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
        (valorSitio p e*valorSitio p f)*(D/((k+2:ℕ):ℝ)^2)

theorem composicion_ponderada_H8 {C γ : ℝ} (hC : 0≤C) (hg : 0<γ)
    (h₁ : InsercionSimpleUniforme C γ) (h₂ : InsercionSimpleUniforme (5*C/4) (3*γ/4)) :
    InsercionDoblePonderada C γ := by
  obtain ⟨K₁,R,D,hR,hD,hfirst⟩ := h₁
  obtain ⟨K₂,R',_,hR',_,hsecond⟩ := h₂
  obtain ⟨K₃,hchild⟩ := clase_hijo_cuartos hC hg
  obtain ⟨K₄,hminor⟩ := estabilidad_marginal_menor hC hg
  obtain ⟨K₅,hdouble⟩ := estabilidad_marginal_menor (C:=5*C/4) (γ:=3*γ/4) (by positivity) (by positivity)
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
  refine ⟨K₁+K₂+K₃+K₄+K₅+K₆+K₇,200*B^2,by positivity,?_⟩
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
    valorSitio p e*valorSitio p f*(1-greenCasillas p e f+correccionWard p e+correccionWard p f)|≤(valorSitio p e*valorSitio p f)*(200*B^2/N^2)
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
      exact par_predictor_ponderado w p v q u z e f a B hB1 hs
        (nonneg_of_mem_doublyStochastic hp.1) hpf rfl hr hsr (hce.trans (down (by linarith)))
        (hc.trans (down (x:=U) (by linarith))) hgc hx (hy.trans (down2 (by linarith)))
        (hr'.trans (down2 (by linarith))) (hsr''.trans (down2 (by linarith)))
    · obtain ⟨hw,hp'⟩ := (soporte_punto w p hp f).2 hf
      simp [hw,hp',factorPredictor]
  · obtain ⟨hw,hp'⟩ := (soporte_punto w p hp e).2 he
    simp [hw,hp',factorPredictor]

theorem insercion_fisica_H8_ponderada {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    InsercionDoblePonderada C γ :=
  composicion_ponderada_H8 hC hg (insercion_fisica_H7 hC hg)
    (insercion_fisica_H7 (by positivity) (by positivity))

end Erdos725.Articulo1
