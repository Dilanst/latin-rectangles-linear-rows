import Erdos725Articulo1.VariacionCesH7
import Erdos725Articulo1.EstabilidadMarginal
import Erdos725Articulo1.CotasFormaTorre

open Matrix Finset

namespace Erdos725.Articulo1

variable {n : ℕ}
abbrev CeldaH7 (k : ℕ) := Fin k × Fin k

def retenidaH7 (e : CeldaH7 (n+1)) (i j : Fin n) : CeldaH7 (n+1) := (e.1.succAbove i,e.2.succAbove j)

noncomputable def sumaMenorH7 (e : CeldaH7 (n+1)) (f : CeldaH7 (n+1)→ℝ) :=
  ∑ i,∑ j,f (retenidaH7 e i j)

noncomputable def sumaBordeH7 (e : CeldaH7 (n+1)) (f : CeldaH7 (n+1)→ℝ) :=
  (∑ j,f (e.1,e.2.succAbove j))+(∑ i,f (e.1.succAbove i,e.2))

theorem separa_suma_H7 (e : CeldaH7 (n+1)) (f : CeldaH7 (n+1)→ℝ) :
    (∑ i,∑ j,f (i,j))= f e+sumaBordeH7 e f+sumaMenorH7 e f := by
  rcases e with ⟨r,c⟩
  unfold sumaBordeH7 sumaMenorH7 retenidaH7
  dsimp only
  rw [Fin.sum_univ_succAbove (fun i => ∑ j,f (i,j)) r,Fin.sum_univ_succAbove (fun j => f (r,j)) c]
  simp_rw [Fin.sum_univ_succAbove (fun j => f (r.succAbove _,j)) c]
  rw [sum_add_distrib]
  ring

theorem suma_borde_erase_H7 (e : CeldaH7 (n+1)) (f : CeldaH7 (n+1)→ℝ) :
    sumaBordeH7 e f=fronteraH7 e.1 e.2 (fun j=>f (e.1,j)) (fun i=>f (i,e.2)) := by
  have h (a : Fin (n+1)) (v : Fin (n+1)→ℝ) :
      (∑ i,v (a.succAbove i))=∑i∈univ.erase a,v i := by
    have ht := Fin.sum_univ_succAbove v a
    have hs := sum_erase_add univ v (mem_univ a)
    linarith only [ht,hs]
  exact congrArg₂ (·+·) (h e.2 (fun j => f (e.1,j))) (h e.1 (fun i => f (i,e.2)))

theorem diferencia_masa_menor_H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (q : Matrix (Fin n) (Fin n) ℝ) (e : CeldaH7 (n+1))
    (hp : p∈doublyStochastic ℝ _) (hq : q∈doublyStochastic ℝ _) :
    (∑ i,∑ j,(q i j-p (e.1.succAbove i) (e.2.succAbove j)))=1-p e.1 e.2 := by
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  obtain ⟨_,hrq,_⟩ := mem_doublyStochastic_iff_sum.mp hq
  have h1 (i : Fin n) : (∑ j,p (e.1.succAbove i) (e.2.succAbove j))=1-p (e.1.succAbove i) e.2 := by
    have h := Fin.sum_univ_succAbove (p (e.1.succAbove i)) e.2
    rw [hr] at h
    linarith only [h]
  have h2 := Fin.sum_univ_succAbove (fun i => p i e.2) e.1
  rw [hc] at h2
  simp only [sum_sub_distrib,hrq,h1,sub_sub_cancel]
  linarith only [h2]

noncomputable def S1H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e : CeldaH7 (n+1)) :=
  sumaMenorH7 e fun f => p f.1 f.2*pesoTorre (p f.1 f.2)*greenCasillas p f e

noncomputable def S2H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e : CeldaH7 (n+1)) :=
  sumaMenorH7 e fun f => pesoTorre (p f.1 f.2)*greenCasillas p f e*(greenCasillas p f f-2)

noncomputable def L2H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (q : Matrix (Fin n) (Fin n) ℝ)
    (e : CeldaH7 (n+1)) := -(∑ i,∑ j,(cDosTorre (q i j)-cDosTorre (p (e.1.succAbove i) (e.2.succAbove j))))/2

noncomputable def iH7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (q : Matrix (Fin n) (Fin n) ℝ)
    (e : CeldaH7 (n+1)) := -(∑ i,∑ j,(pesoTorre (q i j)-pesoTorre (p (e.1.succAbove i) (e.2.succAbove j)))*
        greenCasillas p (retenidaH7 e i j) (retenidaH7 e i j))

theorem cota_CE_fisica_H7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (q : Matrix (Fin n) (Fin n) ℝ)
    (e : CeldaH7 (n+1)) (hp : p∈doublyStochastic ℝ _) (hq : q∈doublyStochastic ℝ _)
    {C g A : ℝ} (hC : 0≤C) (hg : 0≤g) (hA : 0≤A)
    (he : 2*(C/(n+1))≤1/8) (hsize : 4*g+A≤n+1)
    (hm : ∀i j,p i j≤C/(n+1))
    (hG : ∀i j,|greenTorre p i j-(1 : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ) i j|≤g/(n+1))
    (hchild : ∀i j,|q i j-aproximacionMenorGreen p e (e.1.succAbove i) (e.2.succAbove j)|≤
      p (e.1.succAbove i) (e.2.succAbove j)*(A/(n+1)^2)) :
    |L2H7 p q e+S1H7 p e|≤coste_C_H7 C (4*g) A/(n+1)^2 ∧
    |iH7 p q e+2*(1-p e.1 e.2)-S2H7 p e-4*S1H7 p e|≤coste_E_H7 C (4*g) A/(n+1)^2 := by
  let N := (n:ℝ)+1
  have hN : 1≤N := by dsimp [N]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hN0 : 0<N := by linarith only [hN]
  let f := retenidaH7 e
  let v := fun i j => p (e.1.succAbove i) (e.2.succAbove j)
  let u := fun i j => greenCasillas p (f i j) e
  let d := fun i j => greenCasillas p (f i j) (f i j)
  have H (i j) := variacion_CE_casilla_H7 (k:=N) (G:=4*g) hN hC (by positivity) hA he hsize
    ((mem_doublyStochastic_iff_sum.mp hp).1 _ _) ((mem_doublyStochastic_iff_sum.mp hq).1 i j)
    (hm (e.1.succAbove i) (e.2.succAbove j))
    (g:=u i j) (d:=d i j) (by
      have h := green_casillas_coincidencias hG (f i j) e
      simpa [f,retenidaH7,coincidencias,u,Fin.succAbove_ne,mul_div_assoc] using h)
    (by
      have h := green_casillas_coincidencias hG (f i j) (f i j)
      norm_num [d,coincidencias,mul_div_assoc,N] at h ⊢; exact h)
    (by convert hchild i j using 2; unfold aproximacionMenorGreen; dsimp [u,f,retenidaH7]; ring)
  have hsum (z : Fin n→Fin n→ℝ) {B : ℝ} (hB : 0≤B) (hz : ∀i j,|z i j|≤B/N^4) :
      |∑i,∑j,z i j|≤B/N^2 := by
    have h := cota_suma_doble_uniforme z hz
    rw [Fintype.card_fin] at h
    apply h.trans
    have hle : (n:ℝ)≤N := by dsimp [N]; linarith
    calc
      _ ≤ N^2*(B/N^4) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hle 2) (by positivity)
      _ = _ := by field_simp
  have hC' := hsum _ (show 0≤coste_C_H7 C (4*g) A by unfold coste_C_H7 costeCambioH7 costeErrorPesoH7; positivity) (fun i j => (H i j).1)
  have hE' := hsum _ (show 0≤coste_E_H7 C (4*g) A by dsimp [coste_E_H7,costeCambioH7,costeErrorPesoH7]; positivity) (fun i j => (H i j).2)
  have hmass := diferencia_masa_menor_H7 p q e hp hq
  constructor
  · apply Eq.trans_le _ hC'
    congr 1
    unfold L2H7 S1H7 sumaMenorH7
    simp only [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_neg_distrib,retenidaH7,u,f]
  · apply Eq.trans_le _ hE'
    congr 1
    rw [←hmass]
    unfold iH7 S2H7 S1H7 sumaMenorH7
    dsimp only [d,u,f,retenidaH7,excesoPesoH7]
    simp only [mul_sum,←sum_neg_distrib,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

end Erdos725.Articulo1
