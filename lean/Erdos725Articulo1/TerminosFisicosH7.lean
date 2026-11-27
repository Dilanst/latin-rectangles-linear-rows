import Erdos725Articulo1.SumasMenorH7
import Erdos725Articulo1.PrimerOrdenSchur
import Erdos725Articulo1.DetInsercionUniforme

open Matrix Finset
namespace Erdos725.Articulo1

variable {n : ℕ}

noncomputable def principalAccionH7 (p : Matrix (Fin n) (Fin n) ℝ) (e : CeldaH7 n) :=
  ((∑ j,pesoTorre (p e.1 j))*potencialGreen p e (.inl e.1)+
   (∑ i,pesoTorre (p i e.2))*potencialGreen p e (.inr e.2))/2-1+
    pesoTorre (p e.1 e.2)*greenCasillas p e e/2

theorem accion_frontera_H7 (p : Matrix (Fin n) (Fin n) ℝ) (e : CeldaH7 n)
    (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det) :
    principalAccionH7 p e= -fronteraH7 e.1 e.2
      (fun j => pesoTorre (p e.1 j)*potencialGreen p e (.inr j))
      (fun i => pesoTorre (p i e.2)*potencialGreen p e (.inl i))/2 := by
  let u := potencialGreen p e
  let t i j := pesoTorre (p i j)
  have hg (i j) : greenCasillas p (i,j) e=u (.inl i)+u (.inr j) := by
    dsimp [greenCasillas,potencialGreen,u]; ring
  have hr := (ward_margenes_green p hdet e).1 e.1
  have hc := (ward_margenes_green p hdet e).2 e.2
  simp only [ite_true,hg,mul_add,Finset.sum_add_distrib,←Finset.sum_mul] at hr hc
  have h1 := sum_erase_add univ (fun j => t e.1 j*u (.inr j)) (mem_univ e.2)
  have h2 := sum_erase_add univ (fun i => t i e.2*u (.inl i)) (mem_univ e.1)
  change ((∑ j,t e.1 j)*u (.inl e.1)+(∑ i,t i e.2)*u (.inr e.2))/2-1+
    t e.1 e.2*greenCasillas p e e/2= -((∑j∈univ.erase e.2,t e.1 j*u (.inr j))+
    (∑i∈univ.erase e.1,t i e.2*u (.inl i)))/2
  rw [show greenCasillas p e e=u (.inl e.1)+u (.inr e.2) from hg ..]
  dsimp only [t] at *
  linarith only [hr,hc,h1,h2]

noncomputable def iiH7 (p : Matrix (Fin n) (Fin n) ℝ) (e : CeldaH7 n) :=
  fronteraH7 e.1 e.2 (fun j => pesoTorre (p e.1 j)*greenTorre p (.inr j) (.inr j))
    (fun i => pesoTorre (p i e.2)*greenTorre p (.inl i) (.inl i))

noncomputable def iiiH7 (p : Matrix (Fin n) (Fin n) ℝ) (e : CeldaH7 n) :=
  2/n-2+(∑ j,pesoTorre (p e.1 j))*greenTorre p (.inl e.1) (.inl e.1)+
    (∑ i,pesoTorre (p i e.2))*greenTorre p (.inr e.2) (.inr e.2)+
    2*pesoTorre (p e.1 e.2)*greenTorre p (.inl e.1) (.inr e.2)

noncomputable def L3H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e : CeldaH7 (n+1))
    (q : Matrix (Fin n) (Fin n) ℝ) :=
  -Real.log (1-inversaSchur (p.map pesoTorre) e.1 e.2*perturbacionSchur p e q).det/2

theorem logdet_traza_fisica_H7 (hn : 0<n) (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (e : CeldaH7 (n+1)) (q : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit (bloqueMarcado (p.map pesoTorre) e.1 e.2).det)
    (hG : IsUnit (hessianoAjustado (p.map pesoTorre)).det) :
    L3H7 p e q-(iH7 p q e+iiH7 p e-iiiH7 p e)/2=errorLogSchur p e q := by
  let D := p.map pesoTorre
  let j := indiceRetenido e.1 e.2
  let V := (greenTorre p).submatrix j j
  let W := perturbacionSchur p e q
  have he := primer_orden_schur_torre hn D e.1 e.2 (q.map pesoTorre) hA hG
  have ht := traza_green_schur hn D e.1 e.2 hA hG (q.map pesoTorre)
  dsimp only at he ht
  have hs (a : Fin (n+1)) (f : Fin (n+1)→ℝ) :
      (∑i, f (a.succAbove i))=∑i∈univ.erase a,f i := by
    have h := Fin.sum_univ_succAbove f a
    have h' := sum_erase_add univ f (mem_univ a)
    linarith only [h,h']
  have h1 : (∑ a,pesoRetirado D e.1 e.2 a*V a a)=iiH7 p e := by
    simp only [Fintype.sum_sum_type,pesoRetirado,V,j,indiceRetenido,Matrix.submatrix_apply,
      Sum.elim_inl,Sum.elim_inr,Sum.map_inl,Sum.map_inr,iiH7,fronteraH7,D,Matrix.map_apply]
    rw [add_comm,←hs,←hs]
  have h2 : (∑ a,∑ b,(D (e.1.succAbove a) (e.2.succAbove b)-pesoTorre (q a b))*valorIncidencia V a b)=iH7 p q e := by
    simp only [iH7,←sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    dsimp [valorIncidencia,greenCasillas,retenidaH7,V,j,indiceRetenido,D]
    ring
  change L3H7 p e q-_=L3H7 p e q-(V*W).trace/2
  have h3 : (V*W).trace=iiH7 p e+iH7 p q e-iiiH7 p e := by
    change _=(V*W).trace at ht
    rw [←ht,he,←h1,←h2]
    simp only [iiiH7,Nat.cast_add,Nat.cast_one]
    rfl
  rw [h3,add_comm (iiH7 p e)]

end Erdos725.Articulo1
