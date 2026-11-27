import Erdos725Articulo1.InsercionDerivadaH7
import Erdos725Articulo1.H8Ponderada
import Erdos725Articulo1.TrasladoIncrementoTorre
import Erdos725Articulo1.ParExactoTorre
import Erdos725Articulo1.PuntoTorre

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Datos de 6.1 con los sumandos de Ward y Green, a partir de H.7, H.8 y (T). -/
theorem datos_casillas_por_torres : DatosInsercionCasillas := by
  intro M₀ γ hM hγ hg
  have hM0 : 0≤M₀ := by linarith
  obtain ⟨k1,R,D,hR,hD,h1⟩ := insercion_derivada_H7 hM0 hγ
  obtain ⟨k2,V,hV,h2⟩ := insercion_fisica_H8_ponderada hM0 hγ
  obtain ⟨k3,_,B,_,hB,h3⟩ := traslado_incremento_menor hM hγ hg
  let G := constanteGreen M₀ γ
  have hG : 0≤G := (tasas_insercion_positivas hM0 hγ).1
  let C := R+D+V+B+4*G
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨k1+k2+k3+⌈8*M₀⌉₊+2,C,hC,?_⟩
  intro k ℓ hk M inst hcl
  let N : ℝ := (k+2:ℕ)
  have hN : 0<N := by dsimp [N]; positivity
  have hN_eq : N=(k:ℝ)+2 := by simp [N]
  have hlarge : 8*M₀≤N := (Nat.le_ceil _).trans (by dsimp [N]; exact_mod_cast (show ⌈8*M₀⌉₊≤k+2 by omega))
  by_cases hl : ℓ=0
  · have empty (i j) : ¬M i j := by
      intro hij
      have hp : 0<(univ.filter (M i)).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩⟩
      rw [hcl.1 i,hl] at hp
      omega
    exact ⟨fun i j hij => (empty i j hij).elim,fun i j hij => (empty i j hij).elim⟩
  have hlp : 0<(ℓ:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hl)
  have hdeg : 3≤ℓ := by
    have hld := (div_le_iff₀ hlp).mp hcl.2.2.1
    change N≤M₀*ℓ at hld
    by_contra! hh
    have hs : (ℓ:ℝ)≤2 := by exact_mod_cast (show ℓ≤2 by omega)
    nlinarith only [mul_le_mul_of_nonneg_left hs hM0,hlarge,hld,hM]
  let w := matriz M
  let p := (1/(ℓ:ℝ)) • w
  obtain ⟨hp,_,hm,hgap⟩ := punto_torre_regular M hdeg hcl
  change PuntoTorre w p at hp
  have hw (i j) (h : M i j) : w i j=1 := by simp [w,matriz,h]
  have he (i j) (h : M i j) : p i j=1/(ℓ:ℝ) := by simp [p,hw i j h]
  have hsc (i j) : p i j=w i j*Real.exp (Real.log (1/(ℓ:ℝ))+(0:ℝ)) := by
    rw [add_zero,Real.exp_log (one_div_pos.mpr hlp)]
    exact mul_comm _ _
  have dec {t r : ℕ} (hkr : k+2=t+r) (hr : r≤2) (f g : Fin t ↪ Fin (k+2)) (q)
      (hq : PuntoTorre (w.submatrix f g) q) :
      |errorTorre (w.submatrix f g) q-errorTorre w p|≤C/N := by
    obtain ⟨_,_,_,hs⟩ := h3 (by omega) hkr hr p w f g hp.1 hm hcl.2.2.2
      (fun _ => Real.log (1/(ℓ:ℝ))) (fun _ => 0) hsc
    exact (hs p q hp hq).2.trans (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hN.le)
  have single (e : Fin (k+2) × Fin (k+2)) := h1 (k+1) (by omega) w p hp hm hgap e
  have ward (e : Fin (k+2) × Fin (k+2)) : |correccionWard p e|≤C/N := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := single e
    exact hb.trans (div_le_div_of_nonneg_right (by dsimp [C];linarith) hN.le)
  simp only [←hN_eq]
  constructor
  · intro i j hij
    let e := (i,j)
    let u := w.submatrix i.succAbove j.succAbove
    obtain ⟨q,hq,_,s,_,_,r,hd,hf,hr,_⟩ := single e
    change PuntoTorre u q at hq
    refine ⟨correccionWard p e,r,errorTorre u q-errorTorre w p,?_,?_,?_,?_⟩
    · simpa [N] using ward e
    · exact hr.trans (div_le_div_of_nonneg_right (by dsimp [C];linarith) (by positivity))
    · simpa [N] using dec (r:=1) rfl (by norm_num) i.succAboveEmb j.succAboveEmb q hq
    · have ha := cociente_por_error_torre (w i j) w p u q hp hq
      rw [hd.deriv] at hf
      rw [hf,hw i j hij,one_mul,he i j hij] at ha
      convert ha using 1
      ring
  · intro i j hij x y hxy
    let e := (i,j)
    let a := (x,y)
    let f := retenida e a
    let A := w.submatrix i.succAbove j.succAbove
    let u := A.submatrix x.succAbove y.succAbove
    obtain ⟨q,hq,hp8⟩ := h2 k (by omega) w p hp hm hgap e a
    change PuntoTorre u q at hq
    let z := factorPredictor (valorSitio w e*valorSitio w f) w p u q
    let t := 1-greenCasillas p e f+correccionWard p e+correccionWard p f
    have hs : valorSitio p e*valorSitio p f=(1/(ℓ:ℝ)^2) := by
      change p i j*p (i.succAbove x) (j.succAbove y)=_
      rw [he _ _ hij,he _ _ hxy];ring
    change |z-valorSitio p e*valorSitio p f*t|≤(valorSitio p e*valorSitio p f)*(V/N^2) at hp8
    rw [hs] at hp8
    have hL : 0<(ℓ:ℝ)^2 := by positivity
    have hv : |z*(ℓ:ℝ)^2-t|≤V/N^2 := by
      have hd := mul_le_mul_of_nonneg_right hp8 hL.le
      have hu : (z-1/(ℓ:ℝ)^2*t)*(ℓ:ℝ)^2=z*(ℓ:ℝ)^2-t := by field_simp
      have hwv : 1/(ℓ:ℝ)^2*(V/N^2)*(ℓ:ℝ)^2=V/N^2 := by field_simp
      rwa [←hwv,←hu,abs_mul,abs_of_pos hL]
    refine ⟨greenCasillas p e f,correccionWard p e,correccionWard p f,z*(ℓ:ℝ)^2-t,
      errorTorre u q-errorTorre w p,?_,?_,?_,?_,?_,?_⟩
    · have hgv := green_torre_entrada (Nat.zero_lt_succ _) hp.1 hM0 hγ hlarge hm hgap
      have ha := green_casillas_disjuntas hgv e f (Fin.succAbove_ne i x).symm (Fin.succAbove_ne j y).symm
      change |greenCasillas p e f|≤C/N
      exact ha.trans (by rw [←mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; dsimp [C,G];linarith)
    · simpa [N] using ward e
    · simpa [N] using ward f
    · exact hv.trans (div_le_div_of_nonneg_right (by dsimp [C];linarith) (by positivity))
    · simpa [N] using dec (r:=2) rfl (by norm_num)
        (x.succAboveEmb.trans i.succAboveEmb) (y.succAboveEmb.trans j.succAboveEmb) q hq
    · have ha := cociente_por_error_torre (valorSitio w e*valorSitio w f) w p u q hp hq
      change (w i j*w (i.succAbove x) (j.succAbove y))*u.permanent/w.permanent=z*_ at ha
      rw [hw _ _ hij,hw _ _ hxy,one_mul,one_mul] at ha
      change u.permanent/w.permanent=((t+(z*(ℓ:ℝ)^2-t))/(ℓ:ℝ)^2)*_
      simpa only [show (t+(z*(ℓ:ℝ)^2-t))/(ℓ:ℝ)^2=z by field_simp;ring] using ha

/-- Vía de inserción para la ley uniforme del emparejamiento [casillas.tex:15–53]. -/
theorem casillas_por_insercion : HipCasillas := hipCasillas_de_insercion datos_casillas_por_torres

end Erdos725.Articulo1
