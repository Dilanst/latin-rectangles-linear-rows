import Erdos725Articulo1.WardInsercion

open Matrix
namespace Erdos725.Articulo1

/-- Factor de ocupación de una casilla a partir de los dos predictores calculados. -/
noncomputable def factorPredictor {n m : ℕ} (peso : ℝ)
    (w p : Matrix (Fin n) (Fin n) ℝ) (v q : Matrix (Fin m) (Fin m) ℝ) :=
  peso*Real.exp (predictorTorre v q-predictorTorre w p)

theorem dos_factores_predictor {n m k : ℕ} (a b : ℝ)
    (w p : Matrix (Fin n) (Fin n) ℝ) (v q : Matrix (Fin m) (Fin m) ℝ)
    (u z : Matrix (Fin k) (Fin k) ℝ) :
    factorPredictor (a*b) w p u z = factorPredictor a w p v q*factorPredictor b v q u z := by
  unfold factorPredictor
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

private theorem suma_cuatro (a b c d : ℝ) : |a+b+c+d|≤|a|+|b|+|c|+|d| :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

private theorem producto_tres {t a b c : ℝ} (ht : 0≤t) (h1 : t≤1)
    (ha : |a|≤t) (hb : |b|≤2*t) (hc : |c|≤2*t) :
    |(1+a)*(1+b)*(1+c)-(1+a+b+c)|≤12*t^2 := by
  rw [show (1+a)*(1+b)*(1+c)-(1+a+b+c)=a*b+a*c+b*c+a*b*c by ring]
  apply (suma_cuatro _ _ _ _).trans
  simp only [abs_mul]
  have h2 : 0≤2*t := by linarith
  have hab := mul_le_mul ha hb (abs_nonneg _) ht
  have hac := mul_le_mul ha hc (abs_nonneg _) ht
  have hbc := mul_le_mul hb hc (abs_nonneg _) h2
  have habc := mul_le_mul hab hc (abs_nonneg _) (mul_nonneg ht h2)
  nlinarith only [hab,hac,hbc,habc,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h1)]

theorem error_producto_insercion {t a b g x y r : ℝ} (ht : 0≤t) (h1 : t≤1)
    (ha : |a|≤t) (hb : |b|≤t) (hg : |g|≤t)
    (hx : |x|≤t^2) (hy : |y|≤t^2) (hr : |r|≤t^2) :
    |(1+a)*(1-g+x)*(1+b+y)*Real.exp r-(1-g+a+b)|≤50*t^2 := by
  let v := -g+x
  let c := b+y
  let P := (1+a)*(1+v)*(1+c)
  have ht2 : t^2≤t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr h1)]
  have hv : |v|≤2*t := by apply (abs_add_le _ _).trans; rw [abs_neg]; linarith
  have hc : |c|≤2*t := by apply (abs_add_le _ _).trans; linarith
  have hP : |P|≤18 := by
    have hp1 : |1+a|≤2 := (abs_add_le _ _).trans (by simpa using (show 1+|a|≤2 by linarith))
    have hp2 : |1+v|≤3 := (abs_add_le _ _).trans (by simpa using (show 1+|v|≤3 by linarith))
    have hp3 : |1+c|≤3 := (abs_add_le _ _).trans (by simpa using (show 1+|c|≤3 by linarith))
    dsimp only [P]
    rw [abs_mul,abs_mul]
    nlinarith only [mul_le_mul (mul_le_mul hp1 hp2 (abs_nonneg _) (by norm_num)) hp3
      (abs_nonneg _) (by norm_num : (0:ℝ)≤2*3)]
  have hquad : |P-(1+a+v+c)|≤12*t^2 := producto_tres ht h1 ha hv hc
  have hexp : |Real.exp r-1|≤2*t^2 :=
    (Real.abs_exp_sub_one_le (hr.trans (ht2.trans h1))).trans (by linarith only [hr])
  have he : (1+a)*(1-g+x)*(1+b+y)*Real.exp r-(1-g+a+b) =
      (P-(1+a+v+c))+x+y+P*(Real.exp r-1) := by dsimp [P,v,c]; ring
  rw [he]
  apply (suma_cuatro _ _ _ _).trans
  rw [abs_mul]
  linarith only [hquad,hx,hy,mul_le_mul hP hexp (abs_nonneg _) (by norm_num : (0:ℝ)≤18)]

/-- Implicación cuantitativa del corolario de dos casillas a partir de las dos inserciones
y de la estabilidad de la marginal y la corrección en el menor. -/
theorem par_predictor_de_estabilidad {n m k : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ)
    (v q : Matrix (Fin m) (Fin m) ℝ) (u z : Matrix (Fin k) (Fin k) ℝ)
    (e f : Fin n × Fin n) (f' : Fin m × Fin m) (C : ℝ) (hC : 1≤C) (hs : 2*C≤n)
    (hp : 0≤p e.1 e.2) (hf : 0<p f.1 f.2) (hpe : p e.1 e.2≤C/n) (hpf : p f.1 f.2≤C/n)
    (hw : v f'.1 f'.2=w f.1 f.2) {r r' : ℝ}
    (hfirst : factorPredictor (w e.1 e.2) w p v q=p e.1 e.2*(1+correccionWard p e)*Real.exp r)
    (hsecond : factorPredictor (v f'.1 f'.2) v q u z=q f'.1 f'.2*(1+correccionWard q f')*Real.exp r')
    (ha : |correccionWard p e|≤C/n) (hb : |correccionWard p f|≤C/n) (hg : |greenCasillas p e f|≤C/n)
    (hx : |q f'.1 f'.2/p f.1 f.2-(1-greenCasillas p e f)|≤C/(n:ℝ)^2)
    (hy : |correccionWard q f'-correccionWard p f|≤C/(n:ℝ)^2) (hr : |r|≤C/(n:ℝ)^2) (hr' : |r'|≤C/(n:ℝ)^2) :
    |factorPredictor (w e.1 e.2*w f.1 f.2) w p u z-
      p e.1 e.2*p f.1 f.2*(1-greenCasillas p e f+correccionWard p e+correccionWard p f)| ≤
      200*C^4/(n:ℝ)^4 := by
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
  apply (mul_le_mul (mul_le_mul hpe hpf hf.le (by positivity)) herr (abs_nonneg _) (by positivity)).trans
  dsimp only [t]
  apply le_of_eq
  ring

end Erdos725.Articulo1
