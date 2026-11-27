import Erdos725Articulo1.CambioWard
import Erdos725Articulo1.HijoGreen

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def mayoranteWardHijo (C S g L : ℝ) :=
  let M := 12*C+8*g
  let D := 36*(C*S)+8*L
  1+4*C+2*(C*S)+M+D+4*g+4*L+C*S

private theorem peso_torre_acotado {x : ℝ} (hx : 0≤x) (hs : x≤1/8) : |pesoTorre x|≤2*x := by
  rw [abs_of_nonneg (hx.trans (pesos_torre_ge (by linarith))),pesoTorre,div_le_iff₀ (by linarith : 0<1-2*x)]
  nlinarith only [mul_nonneg hx (show 0≤1-3*x by linarith)]

theorem datos_cambio_ward {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1))
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (hq : q∈doublyStochastic ℝ (Fin k))
    {C S g L : ℝ} (hC : 0≤C) (hS : 0≤S) (hg : 0≤g) (hL : 0≤L)
    (hm : ∀ i j, p i j≤C/(k+1:ℕ)) (hsize : 16*C≤(k+1:ℕ)) (hsg : 4*g≤(k+1:ℕ)) (hst : S≤(k+1:ℕ))
    (hcl : ∀ a, |valorSitio q a-valorSitio p (retenida e a)|≤ (S/(k+1:ℕ))*valorSitio p (retenida e a))
    (hgp : ∀ i j, |greenTorre p i j-(1 : Matrix (LineaT (k+1)) (LineaT (k+1)) ℝ) i j|≤g/(k+1:ℕ))
    (hgc : ∀ i j, |greenTorre q i j-greenTorre p ((e.1.succAboveEmb.sumMap e.2.succAboveEmb) i)
      ((e.1.succAboveEmb.sumMap e.2.succAboveEmb) j)|≤L/((k+1:ℕ):ℝ)^2) :
    DatosCambioWard p q e (mayoranteWardHijo C S g L) := by
  let N := ((k+1:ℕ):ℝ)
  let u := C/N
  let M := 12*C+8*g
  let D := 36*(C*S)+8*L
  let B := mayoranteWardHijo C S g L
  have hN : 0<N := by dsimp [N]; positivity
  have h1 : 1≤N := by dsimp [N]; exact_mod_cast Nat.le_add_left 1 k
  have hN2 := sq_nonneg N
  have hu : u≤1/16 := (div_le_iff₀ hN).mpr (by linarith)
  have hu0 : 0≤u := div_nonneg hC hN.le
  have hM : 0≤M := by dsimp [M]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hCS := mul_nonneg hC hS
  have hbudget : B=1+4*C+2*(C*S)+M+D+4*g+4*L+C*S := rfl
  have down {x : ℝ} (h : x≤B) : x/N≤B/N := div_le_div_of_nonneg_right h hN.le
  have down2 {x : ℝ} (h : x≤B) : x/N^2≤B/N^2 := div_le_div_of_nonneg_right h hN2
  have hp0 (a) : 0≤valorSitio p a := nonneg_of_mem_doublyStochastic hp
  have hq0 (a) : 0≤valorSitio q a := nonneg_of_mem_doublyStochastic hq
  have hpu (a) : valorSitio p a≤u := hm _ _
  have hqp (a) : |valorSitio q a-valorSitio p (retenida e a)|≤(C*S)/N^2 :=
    ((hcl a).trans (mul_le_mul_of_nonneg_left (hpu _) (div_nonneg hS hN.le))).trans_eq (by dsimp [u,N]; ring)
  have hqu (a) : valorSitio q a≤2*u := by
    have ht := (div_le_one hN).mpr hst
    have h := mul_le_mul_of_nonneg_right ht (hp0 (retenida e a))
    linarith only [(abs_le.mp (hcl a)).2,h,hpu (retenida e a)]
  have hsma (a) : valorSitio q a≤1/8 := by linarith [hqu a]
  have hsmp (a) : valorSitio p a≤1/8 := by linarith [hpu a]
  have hE (a) : |errorWard p a|≤M/N := (cota_error_ward (fun i j => hp0 (i,j)) hm (by linarith : u≤1/8) hgp a).trans_eq
    (by change 12*(C/N)+8*(g/N)=(12*C+8*g)/N; ring)
  have hG (a b) : |greenCasillas q a b-greenCasillas p (retenida e a) (retenida e b)|≤4*L/N^2 :=
    (cambio_casillas_desde_lineas p q e hgc a b).trans_eq (by ring)
  have hde (a) : |errorWard q a-errorWard p (retenida e a)|≤D/N^2 := by
    let f := retenida e a
    have hgf := green_casillas_coincidencias hgp f f
    have h3 : |greenCasillas p f f|≤3 := by
      have h2 : coincidencias f f=2 := by norm_num [coincidencias]
      rw [h2] at hgf
      have ht : 4*g/N≤1 := (div_le_one hN).mpr hsg
      have hh := abs_sub_le (greenCasillas p f f) 2 0
      simp only [sub_zero,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
      rw [mul_div_assoc] at ht
      linarith only [hgf,ht,hh]
    have hh := diferencia_epsilon_ward (hsmp f) (hsma a) h3
      (b:=greenCasillas q a a)
    have hqp' : |valorSitio p f-valorSitio q a|≤C*S/N^2 := by rw [abs_sub_comm]; exact hqp a
    apply hh.trans
    calc
      _ ≤ 36*((C*S)/N^2)+2*(4*L/N^2) := add_le_add
        (mul_le_mul_of_nonneg_left hqp' (by norm_num)) (mul_le_mul_of_nonneg_left (hG a a) (by norm_num))
      _ = _ := by dsimp [D]; ring
  constructor
  · intro a
    exact (peso_torre_acotado (hp0 a) (hsmp a)).trans ((mul_le_mul_of_nonneg_left (hpu a) (by norm_num)).trans
      (by change 2*(C/N)≤B/N; rw [← mul_div_assoc]; apply down; linarith only [hbudget,hC,hS,hg,hL,hCS,hM,hD]))
  · intro a
    apply (peso_torre_acotado (hq0 a) (hsma a)).trans ((mul_le_mul_of_nonneg_left (hqu a) (by norm_num)).trans ?_)
    rw [show 2*(2*u)=4*C/N by dsimp [u]; ring]; exact down (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD])
  · intro a
    let x := valorSitio p (retenida e a)
    let y := valorSitio q a
    have hv := cambio_varpi (hp0 (retenida e a)) (hq0 a) (hpu (retenida e a)) (hqu a) hu
    change |pesoTorre y-pesoTorre x|≤B/N^2
    rw [show pesoTorre y-pesoTorre x=((pesoTorre y-y)-(pesoTorre x-x))+(y-x) by ring]
    apply (abs_add_le _ _).trans
    apply le_trans _ (down2 (x:=2*(C*S)) (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD]))
    have hr := mul_le_mul_of_nonneg_right (show 8*u≤1 by linarith) (abs_nonneg (y-x))
    change |(pesoTorre y-y)-(pesoTorre x-x)|≤8*u*|y-x| at hv
    rw [mul_div_assoc]
    linarith only [hv,hr,hqp a]
  · intro a; exact (hE a).trans (down (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD]))
  · intro a
    have h := abs_sub_le (errorWard q a) (errorWard p (retenida e a)) 0
    simp only [sub_zero] at h
    apply h.trans
    apply (add_le_add (hde a) (hE _)).trans
    have hh : D/N^2≤D/N := div_le_div_of_nonneg_left hD hN (by nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr h1)])
    exact ((add_le_add hh le_rfl).trans_eq (add_div D M N).symm).trans (down (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD]))
  · intro a; exact (hde a).trans (down2 (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD]))
  · intro a f
    let c := coincidencias (retenida e a) f
    have hc : 0≤c := by dsimp [c,coincidencias]; split <;> split <;> norm_num
    have hh := abs_sub_le (greenCasillas p (retenida e a) f) c 0
    simp only [sub_zero,abs_of_nonneg hc] at hh
    have hhi := green_casillas_coincidencias hgp (retenida e a) f
    have hc' := down (x:=4*g) (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD])
    rw [mul_div_assoc] at hc'
    linarith only [hh,hhi,hc']
  · intro a f; exact (hG a f).trans (down2 (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD]))
  · intro a; exact (cambio_datos_ward (hsmp (retenida e a)) (hsma a)).2.2.2.1
  · intro a
    have h := (cambio_datos_ward (hsmp (retenida e a)) (hsma a)).2.2.1
    rw [abs_sub_comm (valorSitio p _) (valorSitio q _)] at h
    exact h.trans ((hqp a).trans (down2 (by linarith only [hbudget,hC,hg,hL,hCS,hM,hD])))

end Erdos725.Articulo1
