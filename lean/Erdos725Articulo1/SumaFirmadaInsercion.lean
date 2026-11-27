import Erdos725Articulo1.GreenFilaMarcada
import Erdos725Articulo1.TablaInsercion

open Finset Matrix

namespace Erdos725.Articulo1

noncomputable def excesoPesoH7 (x : ℝ) := pesoTorre x-x
noncomputable def cuboPesoH7 (x : ℝ) := x^3/(1-2*x)

theorem exceso_menos_cubo_H7 {x : ℝ} (hx : x<1/2) : pesoTorre x*x=excesoPesoH7 x-cuboPesoH7 x := by
  have h : 1-2*x≠0 := by linarith
  have hp : pesoTorre x*(1-2*x)=x*(1-x) := div_mul_cancel₀ _ h
  have hc : cuboPesoH7 x*(1-2*x)=x^3 := div_mul_cancel₀ _ h
  apply mul_right_cancel₀ h
  unfold excesoPesoH7
  linear_combination (x-1)*hp+hc

theorem suma_S4_frontera {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (hs : ∀i j,p i j<1/2) (r c : Fin n) :
    let v := p.map excesoPesoH7
    let w := p.map pesoTorre
    fronteraH7 r c (fun j => w r j*p r j) (fun i => w i c*p i c)=
      (∑ j,v r j)+(∑ i,v i c)-(∑ j,cuboPesoH7 (p r j))-(∑ i,cuboPesoH7 (p i c))-2*w r c*p r c := by
  let w := p.map pesoTorre
  have h1 := sum_erase_add (univ : Finset (Fin n)) (fun j => w r j*p r j) (mem_univ c)
  have h2 := sum_erase_add (univ : Finset (Fin n)) (fun i => w i c*p i c) (mem_univ r)
  have hi (x y) : w x y*p x y=excesoPesoH7 (p x y)-cuboPesoH7 (p x y) := exceso_menos_cubo_H7 (hs x y)
  conv_rhs at h1 => simp only [hi,sum_sub_distrib]
  conv_rhs at h2 => simp only [hi,sum_sub_distrib]
  dsimp only [w,Matrix.map_apply,fronteraH7] at h1 h2 ⊢
  linarith only [h1,h2]

set_option maxHeartbeats 1000000 in
/-- Cancelación de los trece restos de parte_04.tex, pasos 1 y 2. Las igualdades A–F
describen los términos de Taylor y Schur antes de sumar; los sumandos S₁ y S₂ desaparecen. -/
theorem suma_principal_H7 {k p₀ τ gr gc gx μr μc cub S1 S2 S3 S4 ii d l1 l2 l3 logc c X i₁ i₃ : ℝ}
    (E : Fin 13→ℝ)
    (hA : d=((1+μr)*(gr+gx)+(1+μc)*(gc+gx))/2-1+τ*(gr+2*gx+gc)/2+
      E 1+E 2+E 3+E 4+E 5)
    (hB : l1=(μr+μc)/2+E 6) (hC : l2= -S1+E 7)
    (hD : l3=(i₁+ii-i₃)/2+E 9)
    (hE : i₁= -2*(1-p₀)+S2+4*S1+E 8)
    (hF : logc= -c+E 10) (hc : c=X/2+E 11)
    (hX : X=S3+2*S4+S2+2*S1-((gr+2*gx+gc)-2)-2*p₀+E 12)
    (hSchur : i₃=2/k-2+(1+μr)*gr+(1+μc)*gc+2*τ*gx)
    (hGreen : ii-S3=(2-gr)*(1+μr-τ)+(2-gc)*(1+μc-τ)-
      2*(1-1/(2*k)-(1+μr)*gr-τ*gx)-2*(1-1/(2*k)-(1+μc)*gc-τ*gx))
    (hS4 : S4=μr+μc-cub-2*τ*p₀)
    (hMain : E 0=cub+2*τ*p₀-2*(τ-p₀)-(gr-1)*μr/2-(gc-1)*μc/2-gx*(μr+μc)/2) :
    -d+l1+l2+l3+logc=∑ i, signoErroresH7 i*E i := by
  rw [show (∑ i, signoErroresH7 i*E i)=E 0-E 1-E 2-E 3-E 4-E 5+E 6+E 7+E 8/2+E 9+E 10-E 11-E 12/2 by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    change 1*E 0+((-1)*E 1+((-1)*E 2+((-1)*E 3+((-1)*E 4+((-1)*E 5+(1*E 6+(1*E 7+((1/2)*E 8+(1*E 9+(1*E 10+((-1)*E 11+((-1/2)*E 12+(0)))))))))))))=_
    ring]
  rw [hA,hB,hC,hD,hE,hF,hc,hX,hSchur,hS4,hMain]
  rw [show ii=(ii-S3)+S3 by ring,hGreen]
  ring

end Erdos725.Articulo1
