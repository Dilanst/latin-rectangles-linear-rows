import Erdos725Articulo1.ParticionWardH7

open Matrix Finset

namespace Erdos725.Articulo1

variable {n : ℕ}

theorem cota_X_fisica_H7 {p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (e : CeldaH7 (n+1)) (hp : p∈doublyStochastic ℝ _) {C g : ℝ}
    (hC : 0≤C) (hg : 0≤g) (hc : C/(n+1)≤1/41) (hgs : 4*(g/(n+1))≤1/10)
    (hm : ∀i j,p i j≤C/(n+1))
    (hG : ∀i j,|greenTorre p i j-(1 : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ) i j|≤g/(n+1)) :
    |XH7 p e-(S3H7 p e+2*S4H7 p e+S2H7 p e+2*S1H7 p e-(greenCasillas p e e-2)-2*p e.1 e.2)|≤
      coste_X_H7 C g/(n+1)^2 := by
  let N := (n:ℝ)+1
  let E := 4*g+5*C
  let T := 12*C^2+12*C*g
  let τ := fun f : CeldaH7 (n+1) => pesoTorre (p f.1 f.2)
  let ε := errorWard p
  let G := fun f => greenCasillas p f e
  let t := tildeWardH7 p
  have hN : 0<N := by dsimp [N]; positivity
  have hle : (n:ℝ)≤N := by dsimp [N]; linarith
  change ∀ i j,p i j≤C/N at hm
  change C/N≤1/41 at hc
  change ∀ i j, |greenTorre p i j-(1 : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ) i j|≤g/N at hG
  have hE : 0≤E := by dsimp [E]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have h0 := (mem_doublyStochastic_iff_sum.mp hp).1
  have hdiag (f : CeldaH7 (n+1)) : |greenCasillas p f f-2|≤4*(g/N) := by
    have h := green_casillas_coincidencias hG f f
    norm_num [coincidencias,N] at h ⊢
    exact h
  have hε (f) : |t f|≤T/N^2 ∧ |ε f|≤E/N := by
    have h := epsilon_H7 (h0 f.1 f.2) (hm f.1 f.2) hc (hdiag f) hgs
    exact ⟨h.1.trans_eq (by dsimp only [T]; ring),h.2.trans_eq (by dsimp only [E]; ring)⟩
  have hτ (f : CeldaH7 (n+1)) : |τ f|≤2*C/N := by
    have h := peso_y_exceso_H7 (h0 f.1 f.2) (hm f.1 f.2) (hc.trans (by norm_num))
    rw [abs_of_nonneg (show 0≤τ f by dsimp [τ]; linarith only [h0 f.1 f.2,h.1])]
    have hle' := mul_le_mul_of_nonneg_left (hm f.1 f.2) (by norm_num : (0:ℝ)≤7/6)
    dsimp only [τ]
    rw [show 2*C/N=2*(C/N) by ring]
    linarith only [h.2.2.1,hle',div_nonneg hC hN.le]
  have hg0 : |G e|≤3 := by
    have h := abs_add_le (G e-2) 2
    rw [sub_add_cancel,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,hdiag e,hgs]
  have hmark : |τ e*ε e*G e|≤6*C*E/N^2 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (hτ e) (hε e).2 (abs_nonneg _) (by positivity)) hg0 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  let B := fun f => τ f*(ε f*(G f-1)+t f)
  let I := fun f => τ f*G f*t f
  let B0 := 2*C*(4*g*E+T)
  let I0 := 8*C*g*T
  have hB0 : 0≤B0 := by dsimp only [B0]; positivity
  have hI0 : 0≤I0 := by dsimp only [I0]; positivity
  have hB (f) (hcod : coincidencias f e=1) : |B f|≤B0/N^3 := by
    have hgreen := green_casillas_coincidencias hG f e
    rw [hcod] at hgreen
    have hprod : |ε f*(G f-1)|≤(E/N)*(4*(g/N)) := by
      rw [abs_mul]; exact mul_le_mul (hε f).2 hgreen (abs_nonneg _) (by positivity)
    dsimp only [B]
    rw [abs_mul]
    exact (mul_le_mul (hτ f) ((abs_add_le ..).trans (add_le_add hprod (hε f).1))
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [B0]; ring)
  have hbs (y : Fin n→CeldaH7 (n+1)) (hy : ∀i,coincidencias (y i) e=1) : |∑i,B (y i)|≤B0/N^2 := by
    have h := cota_suma_uniforme (fun i => B (y i)) (fun i => hB _ (hy i))
    rw [Fintype.card_fin] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hle (by positivity : 0≤B0/N^3)).trans_eq (by field_simp))
  have hfront : |sumaBordeH7 e B|≤2*B0/N^2 := by
    apply (abs_add_le ..).trans
    exact (add_le_add (hbs (fun j=>(e.1,e.2.succAbove j)) (by simp [coincidencias,Fin.succAbove_ne]))
      (hbs (fun i=>(e.1.succAbove i,e.2)) (by simp [coincidencias,Fin.succAbove_ne]))).trans_eq (by ring)
  have hI (i j : Fin n) : |I (retenidaH7 e i j)|≤I0/N^4 := by
    let f := retenidaH7 e i j
    have hgreen : |G f|≤4*(g/N) := by
      simpa [G,f,retenidaH7,coincidencias,Fin.succAbove_ne] using green_casillas_coincidencias hG f e
    dsimp only [I]
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (hτ f) hgreen (abs_nonneg _) (by positivity)) (hε f).1
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [I0]; ring)
  have hinter : |sumaMenorH7 e I|≤I0/N^2 := by
    have h := cota_suma_doble_uniforme _ hI
    rw [Fintype.card_fin] at h
    apply h.trans
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hle 2)
      (by positivity : 0≤I0/N^4)).trans_eq (by field_simp)
  rw [particion_X_H7]
  apply (abs_sub ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hmark hfront)) hinter))
    (hε e).1).trans_eq
  dsimp only [coste_X_H7,B0,I0,E,T,N]
  ring

noncomputable def coste_F_H7 (C g D : ℝ) := D^2+2*C*D+coste_X_H7 C g/2

theorem cota_F_fisica_H7 {p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (e : CeldaH7 (n+1)) (hp : p∈doublyStochastic ℝ _) {C g D : ℝ}
    (hC : 0≤C) (hg : 0≤g) (hD : 0≤D) (hc : C/(n+1)≤1/41) (hgs : 4*(g/(n+1))≤1/10)
    (hs : D/(n+1)≤1/2) (hm : ∀i j,p i j≤C/(n+1))
    (hG : ∀i j,|greenTorre p i j-(1 : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ) i j|≤g/(n+1))
    (hWard : |correccionWard p e|≤D/(n+1)) :
    |Real.log (1+correccionWard p e)-(S3H7 p e+2*S4H7 p e+S2H7 p e+2*S1H7 p e-
      (greenCasillas p e e-2)-2*p e.1 e.2)/2|≤coste_F_H7 C g D/(n+1)^2 := by
  let N := (n:ℝ)+1
  let x := p e.1 e.2
  let c := correccionWard p e
  let X := XH7 p e
  let Y := S3H7 p e+2*S4H7 p e+S2H7 p e+2*S1H7 p e-(greenCasillas p e e-2)-2*x
  have hN : 0<N := by dsimp [N]; positivity
  change |c|≤D/N at hWard
  have hx := (mem_doublyStochastic_iff_sum.mp hp).1 e.1 e.2
  have hsmall := (hm e.1 e.2).trans hc
  have h1 : 0<1-x := by dsimp [x]; linarith only [hsmall]
  have h2 : 0<1-2*x := by dsimp [x]; linarith only [hsmall]
  have heq : c-X/2=(x/(1-x))*c := by
    change (1-x)/(2*(1-2*x))*X-X/2=x/(1-x)*((1-x)/(2*(1-2*x))*X)
    apply mul_right_cancel₀ (show 2*(1-2*x)≠0 by positivity)
    rw [sub_mul,mul_right_comm ((1-x)/(2*(1-2*x))),div_mul_cancel₀ _ (show 2*(1-2*x)≠0 by positivity)]
    rw [mul_assoc (x/(1-x)),mul_right_comm ((1-x)/(2*(1-2*x))),div_mul_cancel₀ _ (show 2*(1-2*x)≠0 by positivity),←mul_assoc (x/(1-x)),div_mul_cancel₀ _ h1.ne']
    ring
  have hr : |x/(1-x)|≤2*C/N := by
    have hxp : 0≤x := hx
    rw [abs_of_nonneg (div_nonneg hxp h1.le),div_le_iff₀ h1]
    have hmax : x≤C/N := hm e.1 e.2
    have ha : 0≤C/N := div_nonneg hC hN.le
    have hs' : x≤1/2 := hsmall.trans (by norm_num)
    rw [show 2*C/N=2*(C/N) by ring]
    nlinarith only [hmax,mul_le_mul_of_nonneg_right hs' ha]
  have hA : |Real.log (1+c)-c|≤D^2/N^2 := (log_resto_delta_H7 (hWard.trans hs)).trans
    ((show c^2≤(D/N)^2 by rw [←sq_abs c,sq,sq]; exact mul_le_mul hWard hWard (abs_nonneg _) (div_nonneg hD hN.le)).trans_eq (by ring))
  have hB : |c-X/2|≤2*C*D/N^2 := by
    rw [heq,abs_mul]
    exact (mul_le_mul hr hWard (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hE : |X-Y|≤coste_X_H7 C g/N^2 := cota_X_fisica_H7 e hp hC hg hc hgs hm hG
  have hE' := div_le_div_of_nonneg_right hE (by norm_num : (0:ℝ)≤2)
  change |Real.log (1+c)-Y/2|≤_
  rw [show Real.log (1+c)-Y/2=(Real.log (1+c)-c)+(c-X/2)+(X-Y)/2 by ring]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add hA hB))
    (by simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using hE')).trans_eq
  dsimp only [coste_F_H7,N]
  ring

end Erdos725.Articulo1
