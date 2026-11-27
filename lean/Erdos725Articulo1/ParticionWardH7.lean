import Erdos725Articulo1.SumasMenorH7
import Erdos725Articulo1.ResiduoWardH7

open Matrix Finset

namespace Erdos725.Articulo1

variable {n : ℕ}

noncomputable def S3H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e : CeldaH7 (n+1)) :=
  sumaBordeH7 e fun f => pesoTorre (p f.1 f.2)*(greenCasillas p f f-2)

noncomputable def S4H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e : CeldaH7 (n+1)) :=
  sumaBordeH7 e fun f => pesoTorre (p f.1 f.2)*p f.1 f.2

noncomputable def XH7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e : CeldaH7 (n+1)) :=
  (∑i,∑j,pesoTorre (p i j)*errorWard p (i,j)*greenCasillas p e (i,j))-errorWard p e

noncomputable def tildeWardH7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (f : CeldaH7 (n+1)) :=
  errorWard p f-(greenCasillas p f f-2)-2*p f.1 f.2

theorem green_casillas_simetrica_H7 {k : ℕ} (p : Matrix (Fin k) (Fin k) ℝ) (e f : CeldaH7 k) :
    greenCasillas p e f=greenCasillas p f e := by
  have hs (a b : LineaT k) : greenTorre p a b=greenTorre p b a :=
    congrFun (congrFun (simetria_inversa_hessiano (p.map pesoTorre)) b) a
  dsimp only [greenCasillas]
  rw [hs (.inl e.1) (.inl f.1),hs (.inl e.1) (.inr f.2),hs (.inr e.2) (.inl f.1),hs (.inr e.2) (.inr f.2)]
  ring

theorem particion_X_H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e : CeldaH7 (n+1)) :
    let τ := fun f : CeldaH7 (n+1) => pesoTorre (p f.1 f.2)
    let G := fun f => greenCasillas p f e
    let ε := errorWard p
    let t := tildeWardH7 p
    XH7 p e-(S3H7 p e+2*S4H7 p e+S2H7 p e+2*S1H7 p e-(G e-2)-2*p e.1 e.2)=
      τ e*ε e*G e+sumaBordeH7 e (fun f => τ f*(ε f*(G f-1)+t f))+
        sumaMenorH7 e (fun f => τ f*G f*t f)-t e := by
  let τ := fun f : CeldaH7 (n+1) => pesoTorre (p f.1 f.2)
  let G := fun f => greenCasillas p f e
  let x := fun f : CeldaH7 (n+1) => p f.1 f.2
  let d := fun f => greenCasillas p f f-2
  let ε := errorWard p
  let t := tildeWardH7 p
  have heq (f) : ε f=d f+2*x f+t f := by dsimp only [ε,d,x,t,tildeWardH7]; ring
  have hX : XH7 p e=τ e*ε e*G e+sumaBordeH7 e (fun f => τ f*ε f*G f)+
      sumaMenorH7 e (fun f => τ f*ε f*G f)-ε e := by
    unfold XH7
    simp_rw [green_casillas_simetrica_H7 p e (_,_)]
    exact congrArg (·-ε e) (separa_suma_H7 e (fun f => τ f*ε f*G f))
  have h1 (f) : τ f*ε f*G f=τ f*d f+2*(τ f*x f)+τ f*(ε f*(G f-1)+t f) := by
    linear_combination τ f*heq f
  have h2 (f) : τ f*ε f*G f=τ f*G f*d f+2*(x f*τ f*G f)+τ f*G f*t f := by
    rw [heq]; ring
  have hB := congrArg (sumaBordeH7 e) (funext h1)
  have hI := congrArg (sumaMenorH7 e) (funext h2)
  dsimp only [sumaBordeH7,sumaMenorH7] at hB hI
  simp only [sum_add_distrib,←mul_sum] at hB hI
  dsimp only
  rw [hX]
  change _-(sumaBordeH7 e (fun f=>τ f*d f)+2*sumaBordeH7 e (fun f=>τ f*x f)+
    sumaMenorH7 e (fun f=>τ f*G f*d f)+2*sumaMenorH7 e (fun f=>x f*τ f*G f)-d e-2*x e)=
    τ e*ε e*G e+sumaBordeH7 e (fun f=>τ f*(ε f*(G f-1)+t f))+sumaMenorH7 e (fun f=>τ f*G f*t f)-t e
  unfold sumaBordeH7 sumaMenorH7
  linear_combination hB+hI-heq e

noncomputable def coste_X_H7 (C g : ℝ) :=
  let E := 4*g+5*C
  let T := 12*C^2+12*C*g
  6*C*E+4*C*(4*g*E+T)+8*C*g*T+T

end Erdos725.Articulo1
