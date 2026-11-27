import Erdos725Articulo1.SumaFirmadaInsercion

open Finset Matrix

namespace Erdos725.Articulo1

/-- Reagrupación de los trece términos con una cota común para cada grupo. -/
theorem suma_uniforme_H7 {k x τ gr gc gx μ ν cub S1 S2 S3 S4 ii d l1 l2 l3 L i₁ i₃ : ℝ}
    {a b c t u v m : ℝ}
    (hA : abs (d-(((1+μ)*(gr+gx)+(1+ν)*(gc+gx))/2-1+τ*(gr+2*gx+gc)/2)) ≤ a)
    (hB : abs (l1-(μ+ν)/2) ≤ b) (hC : abs (l2+S1) ≤ c)
    (hD : abs (l3-(i₁+ii-i₃)/2) ≤ t)
    (hE : abs (i₁+2*(1-x)-S2-4*S1) ≤ u)
    (hF : abs (L-(S3+2*S4+S2+2*S1-((gr+2*gx+gc)-2)-2*x)/2) ≤ v)
    (hSchur : i₃=2/k-2+(1+μ)*gr+(1+ν)*gc+2*τ*gx)
    (hGreen : ii-S3=(2-gr)*(1+μ-τ)+(2-gc)*(1+ν-τ)-
      2*(1-1/(2*k)-(1+μ)*gr-τ*gx)-2*(1-1/(2*k)-(1+ν)*gc-τ*gx))
    (hS4 : S4=μ+ν-cub-2*τ*x)
    (hMain : abs (cub+2*τ*x-2*(τ-x)-(gr-1)*μ/2-(gc-1)*ν/2-gx*(μ+ν)/2) ≤ m) :
    abs (-d+l1+l2+l3-L) ≤ m+a+b+c+t+u/2+v := by
  let X := S3+2*S4+S2+2*S1-((gr+2*gx+gc)-2)-2*x
  let A := ((1+μ)*(gr+gx)+(1+ν)*(gc+gx))/2-1+τ*(gr+2*gx+gc)/2
  let M := cub+2*τ*x-2*(τ-x)-(gr-1)*μ/2-(gc-1)*ν/2-gx*(μ+ν)/2
  let E : Fin 13→ℝ := ![M,d-A,0,0,0,0,l1-(μ+ν)/2,l2+S1,i₁+2*(1-x)-S2-4*S1,
    l3-(i₁+ii-i₃)/2,-(L-X/2),0,0]
  have H := suma_principal_H7 (p₀:=x) (logc:=-L) (c:=X/2) (X:=X) E
    (by change d=A+(d-A)+0+0+0+0; ring)
    (by change l1=(μ+ν)/2+(l1-(μ+ν)/2); ring)
    (by change l2= -S1+(l2+S1); ring)
    (by change l3=(i₁+ii-i₃)/2+(l3-(i₁+ii-i₃)/2); ring)
    (by change i₁= -2*(1-x)+S2+4*S1+(i₁+2*(1-x)-S2-4*S1); ring)
    (by change -L= -(X/2)+ -(L-X/2); ring)
    (by change X/2=X/2+0; ring) (by change X=X+0; ring)
    hSchur hGreen hS4 (by rfl)
  rw [show (∑i,signoErroresH7 i*E i)=M-(d-A)+(l1-(μ+ν)/2)+(l2+S1)+
    (i₁+2*(1-x)-S2-4*S1)/2+(l3-(i₁+ii-i₃)/2)-(L-X/2) by
    simp [Fin.sum_univ_succ,signoErroresH7,E]
    ring] at H
  change abs (d-A) ≤ a at hA
  change abs (M) ≤ m at hMain
  change abs (L-X/2) ≤ v at hF
  rw [sub_eq_add_neg (-d+l1+l2+l3) L,H]
  rw [abs_le] at *
  constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,hC.1,hC.2,hD.1,hD.2,hE.1,hE.2,
    hF.1,hF.2,hMain.1,hMain.2]

end Erdos725.Articulo1
