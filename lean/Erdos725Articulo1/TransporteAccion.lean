import Erdos725Articulo1.AccionLocal

open Finset Matrix
namespace Erdos725.Articulo1

private theorem suma_sin_marca {k : ℕ} (r : Fin (k+1)) (f : Fin (k+1)→ℝ) :
    (∑ i,f (r.succAbove i))=∑ i∈univ.erase r,f i := by
  linarith only [Fin.sum_univ_succAbove f r,sum_erase_add univ f (mem_univ r)]

theorem transporte_lineal_accion {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : Matrix (Fin k) (Fin k) ℝ) (r c : Fin (k+1))
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (hq : q∈doublyStochastic ℝ (Fin k))
    (a b : Fin (k+1)→ℝ) :
    (∑ i,∑ j,(p (r.succAbove i) (c.succAbove j)-q i j)*(a (r.succAbove i)+b (c.succAbove j))) =
    -fronteraH7 r c (fun j => p r j*b j) (fun i => p i c*a i) := by
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  obtain ⟨_,hr',hc'⟩ := mem_doublyStochastic_iff_sum.mp hq
  have H (i : Fin k) : (∑ j,(p (r.succAbove i) (c.succAbove j)-q i j))= -p (r.succAbove i) c := by
    rw [sum_sub_distrib,hr']
    linarith only [Fin.sum_univ_succAbove (p (r.succAbove i)) c,hr (r.succAbove i)]
  have H' (j : Fin k) : (∑ i,(p (r.succAbove i) (c.succAbove j)-q i j))= -p r (c.succAbove j) := by
    rw [sum_sub_distrib,hc']
    linarith only [Fin.sum_univ_succAbove (fun i => p i (c.succAbove j)) r,hc (c.succAbove j)]
  simp only [mul_add,sum_add_distrib,← sum_mul,H]
  rw [sum_comm (f:=fun i j => (p (r.succAbove i) (c.succAbove j)-q i j)*b (c.succAbove j))]
  simp only [← sum_mul,H',neg_mul,sum_neg_distrib,fronteraH7]
  rw [suma_sin_marca r (fun i => p i c*a i),suma_sin_marca c (fun j => p r j*b j)]
  ring

private theorem suma_abs_frontera {n : ℕ} (r c : Fin n) (p : Matrix (Fin n) (Fin n) ℝ)
    (hp : p∈doublyStochastic ℝ (Fin n)) (a b : Fin n→ℝ) {V u : ℝ} (hu : u≤1/8)
    (hm : ∀ i j,p i j≤u) (ha : ∀ i,i≠r → |a i|≤V) (hb : ∀ j,j≠c → |b j|≤V) (hV : 0≤V) :
    |fronteraH7 r c (fun j => pesoTorre (p r j)*b j) (fun i => pesoTorre (p i c)*a i)-
      fronteraH7 r c (fun j => p r j*b j) (fun i => p i c*a i)|≤4*u*V := by
  obtain ⟨hpos,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  have hU := (hpos r c).trans (hm r c)
  have one (d : Fin n) (f z : Fin n → ℝ) (hs : ∑ i,f i=1)
      (hp0 : ∀ i,0≤f i) (hsz : ∀ i, f i≤u) (hz : ∀ i,i≠d → |z i|≤V) :
      |∑ i∈univ.erase d,(pesoTorre (f i)-f i)*z i|≤2*u*V := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i∈univ.erase d,2*u*f i*V := sum_le_sum fun i hi => by
        rw [abs_mul]; exact mul_le_mul (diferencia_peso_insercion (hp0 i) (hsz i) hu)
          (hz i (mem_erase.mp hi).1) (abs_nonneg _) (mul_nonneg (by linarith) (hp0 i))
      _ ≤ ∑ i,2*u*f i*V := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ =>
        mul_nonneg (mul_nonneg (by linarith) (hp0 i)) hV
      _ = _ := by simp only [← sum_mul,← mul_sum,hs,mul_one]
  have he := abs_add_le (∑ j∈univ.erase c,(pesoTorre (p r j)-p r j)*b j)
    (∑ i∈univ.erase r,(pesoTorre (p i c)-p i c)*a i)
  simp only [sub_mul,sum_sub_distrib] at he
  unfold fronteraH7
  rw [show ∀ x y z t : ℝ,x+y-(z+t)=(x-z)+(y-t) by intros; ring]
  apply he.trans
  have h1 := one c (p r) b (hr r) (hpos r) (hm r) hb
  have h2 := one r (fun i => p i c) a (hc c) (fun i => hpos i c) (fun i => hm i c) ha
  simp only [sub_mul,sum_sub_distrib] at h1 h2
  linarith

theorem resto_dual_menor_masa {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1))
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (hq : q∈doublyStochastic ℝ (Fin k))
    {u V t z : ℝ} (hm : ∀ i j,p i j≤u) (hu : u≤1/8) (hV : 0≤V) (ht : 0≤t) (ht' : t≤1/2) (hz : 0≤z)
    (hG : ∀ i j,|greenTorre p i j-(1 : Matrix (LineaT (k+1)) (LineaT (k+1)) ℝ) i j|≤V)
    (habs : ∀ i j, |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤p (e.1.succAbove i) (e.2.succAbove j)*t)
    (hlin : ∀ i j, |q i j-aproximacionMenorGreen p e (e.1.succAbove i) (e.2.succAbove j)|≤
        p (e.1.succAbove i) (e.2.succAbove j)*z) :
    let P := p.submatrix e.1.succAbove e.2.succAbove
    let β := potencialGreen p e
    |sumaCeldas (fun i j => valorDualRel (P i j) (q i j))+
      fronteraH7 e.1 e.2 (fun j => pesoTorre (p e.1 j)*β (.inr j)) (fun i => pesoTorre (p i e.2)*β (.inl i))/2|
      ≤ (k+1:ℕ)*(8*t^3+u*t^2+t*z/2)+4*u*V := by
  dsimp only
  let P := p.submatrix e.1.succAbove e.2.succAbove
  let β := potencialGreen p e
  let a (i : Fin (k+1)) := β (.inl i)
  let b (j : Fin (k+1)) := β (.inr j)
  let g (i j : Fin k) := greenCasillas p (e.1.succAbove i,e.2.succAbove j) e
  let B := 8*t^3+u*t^2+t*z/2
  obtain ⟨hpos,hr,_⟩ := mem_doublyStochastic_iff_sum.mp hp
  have hU := (hpos e.1 e.2).trans (hm e.1 e.2)
  have hB : 0≤B := by dsimp [B];positivity
  have hh (i j : Fin k) : |valorDualRel (P i j) (q i j)-(P i j-q i j)*g i j/2|≤P i j*B :=
    resto_accion_por_masa (hpos _ _) (hm _ _) hu ht ht' (habs i j) (hlin i j)
  have hMass (i : Fin k) : ∑ j,P i j≤1 := by
    have h := Fin.sum_univ_succAbove (p (e.1.succAbove i)) e.2
    rw [hr] at h
    dsimp only [P,submatrix_apply];linarith only [h,hpos (e.1.succAbove i) e.2]
  have row (i : Fin k) : |∑ j,(valorDualRel (P i j) (q i j)-(P i j-q i j)*g i j/2)|≤B := by
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => hh i j).trans ?_)
    rw [← sum_mul];simpa using mul_le_mul_of_nonneg_right (hMass i) hB
  have hs := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=univ) (fun i _ => row i))
  simp only [sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  let Fr := fronteraH7 e.1 e.2 (fun j => p e.1 j*b j) (fun i => p i e.2*a i)
  let Fτ := fronteraH7 e.1 e.2 (fun j => pesoTorre (p e.1 j)*b j) (fun i => pesoTorre (p i e.2)*a i)
  have htr : (∑ i,∑ j,(P i j-q i j)*g i j)= -Fr := by
    have h (i j : Fin k) : g i j=a (e.1.succAbove i)+b (e.2.succAbove j) := by
      dsimp [g,a,b,β,potencialGreen,greenCasillas];ring
    simp_rw [h];exact transporte_lineal_accion p q e.1 e.2 hp hq a b
  rw [htr] at hs
  have hgg (i j : LineaT (k+1)) (h : i≠j) : |greenTorre p i j|≤V := by simpa [Matrix.one_apply,h] using hG i j
  have ha (i : Fin (k+1)) (hi : i≠e.1) : |a i|≤2*V :=
    (abs_add_le _ _).trans (by linarith only [hgg (.inl i) (.inl e.1) (by simpa),hgg (.inl i) (.inr e.2) (by simp)])
  have hb (j : Fin (k+1)) (hj : j≠e.2) : |b j|≤2*V :=
    (abs_add_le _ _).trans (by linarith only [hgg (.inr j) (.inl e.1) (by simp),hgg (.inr j) (.inr e.2) (by simpa)])
  have hf : |Fτ-Fr|≤4*u*(2*V) := suma_abs_frontera e.1 e.2 p hp a b hu hm ha hb (by positivity)
  change |(∑ i,∑ j,valorDualRel (P i j) (q i j))+Fτ/2|≤_
  rw [show ∀ A : ℝ,A+Fτ/2=(A-(-Fr)/2)+(Fτ-Fr)/2 by intro;ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change _≤((k+1:ℕ):ℝ)*B+4*u*V
  push_cast
  nlinarith only [hs,hf,hB]

end Erdos725.Articulo1
