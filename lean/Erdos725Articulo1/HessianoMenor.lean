import Erdos725Articulo1.MenorLinealGreen

open Finset Matrix
namespace Erdos725.Articulo1

theorem cambio_varpi {x y u : ℝ} (hx : 0≤x) (hy : 0≤y) (hx' : x≤u) (hy' : y≤2*u)
    (hu : u≤1/16) :
    |(pesoTorre y-y)-(pesoTorre x-x)|≤8*u*|y-x| := by
  have h1 : 0<1-2*x := by linarith
  have h2 : 0<1-2*y := by linarith
  have he : (pesoTorre y-y)-(pesoTorre x-x)=(y-x)*((x+y-2*x*y)/((1-2*x)*(1-2*y))) := by
    unfold pesoTorre
    field_simp [h1.ne',h2.ne',show 1-y*2≠0 by linarith,show 1-x*2≠0 by linarith]
    ring
  have hpos : 0≤x+y-2*x*y := by nlinarith only [mul_nonneg hx h2.le,hy]
  have hb : (x+y-2*x*y)/((1-2*x)*(1-2*y))≤8*u := by
    rw [div_le_iff₀ (mul_pos h1 h2)]
    have hu0 := hx.trans hx'
    have hm := mul_le_mul (show (3/4:ℝ)≤1-2*x by linarith) (show (3/4:ℝ)≤1-2*y by linarith)
      (by norm_num) h1.le
    nlinarith only [mul_le_mul_of_nonneg_left hm hu0,hx',hy',mul_nonneg hx hy,hu0]
  rw [he,abs_mul,abs_div,abs_of_nonneg hpos,abs_of_pos (mul_pos h1 h2),mul_comm (8*u)]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private theorem cambio_masa_tau {k : ℕ} (p : Fin (k+1)→ℝ) (q : Fin k→ℝ) (e : Fin (k+1))
    {u t : ℝ} (hu : u≤1/16) (ht : 0≤t) (ht1 : t≤1)
    (hp : ∀ j, 0≤p j) (hm : ∀ j, p j≤u) (hq : ∀ j, 0≤q j)
    (hs : ∑ j, p j=1) (hs' : ∑ j, q j=1)
    (hcl : ∀ j, |q j-p (e.succAbove j)|≤t*p (e.succAbove j)) :
    |(∑ j, pesoTorre (q j))-(∑ j, pesoTorre (p j))|≤8*u*t+2*u^2 := by
  have hu0 := (hp e).trans (hm e)
  have hsplit := Fin.sum_univ_succAbove p e
  rw [hs] at hsplit
  have hdel : |pesoTorre (p e)-p e|≤2*u^2 := (diferencia_peso_insercion (hp e) (hm e) (by linarith)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left (hm e) hu0])
  have heq : (∑ j, pesoTorre (q j))-(∑ j, pesoTorre (p j)) =
      (∑ j, ((pesoTorre (q j)-q j)-(pesoTorre (p (e.succAbove j))-p (e.succAbove j))))-(pesoTorre (p e)-p e) := by
    simp only [sum_sub_distrib,hs']
    linarith only [Fin.sum_univ_succAbove (fun j => pesoTorre (p j)) e,hsplit]
  rw [heq]
  apply (abs_sub _ _).trans (add_le_add _ hdel)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, (8*u*t)*p (e.succAbove j) := by
      apply sum_le_sum
      intro j _
      have hpu := hm (e.succAbove j)
      have hq2 : q j≤2*u := by nlinarith only [(abs_le.mp (hcl j)).2,hpu,mul_le_mul_of_nonneg_right ht1 (hp (e.succAbove j))]
      apply (cambio_varpi (hp _) (hq _) hpu hq2 hu).trans
      exact (mul_le_mul_of_nonneg_left (hcl j) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have hret : ∑ j, p (e.succAbove j)≤1 := by linarith only [hsplit,hp e]
      simpa using mul_le_mul_of_nonneg_left hret (by positivity : 0≤8*u*t)

theorem hessiano_menor_entrada {k : ℕ} (hk : 0<k) (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1))
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (hq : q∈doublyStochastic ℝ (Fin k))
    {u t : ℝ} (hu : u≤1/16) (ht : 0≤t) (ht1 : t≤1) (hm : ∀ i j,p i j≤u)
    (hcl : ∀ i j, |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤t*p (e.1.succAbove i) (e.2.succAbove j))
    (a b : LineaT k) :
    let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
    |hessianoAjustado (q.map pesoTorre) a b-hessianoAjustado (p.map pesoTorre) (f a) (f b)|≤
      10*u*t+2*u^2+1/((k+1:ℕ):ℝ)^2 := by
  obtain ⟨h0,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  obtain ⟨h0',hr',hc'⟩ := mem_doublyStochastic_iff_sum.mp hq
  let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
  let P := masaBloque (p.map pesoTorre)
  let Q := masaBloque (q.map pesoTorre)
  have hu0 := (h0 e.1 e.2).trans (hm e.1 e.2)
  have hline (i : LineaT k) : |(∑ j,Q i j)-(∑ j,P (f i) j)|≤8*u*t+2*u^2 := by
    cases i with
    | inl i =>
      simpa [Q,P,f,masaBloque,Fintype.sum_sum_type] using (cambio_masa_tau (p (e.1.succAbove i)) (q i) e.2
        hu ht ht1 (h0 _) (hm _) (h0' _) (hr _) (hr' _) (hcl i))
    | inr j =>
      simpa [Q,P,f,masaBloque,Fintype.sum_sum_type] using (cambio_masa_tau (fun i => p i (e.2.succAbove j))
        (fun i => q i j) e.1 hu ht ht1 (fun i => h0 _ _) (fun i => hm _ _) (fun i => h0' _ _) (hc _) (hc' _) (fun i => hcl i j))
  have hentry (i j : Fin k) : |pesoTorre (q i j)-pesoTorre (p (e.1.succAbove i) (e.2.succAbove j))|≤2*u*t := by
    let x := p (e.1.succAbove i) (e.2.succAbove j)
    let y := q i j
    have hx : x≤u := hm _ _
    have hx0 : 0≤x := h0 _ _
    have hc : |y-x|≤t*x := hcl i j
    have hy : y≤2*u := by nlinarith only [(abs_le.mp hc).2,hx,mul_le_mul_of_nonneg_right ht1 hx0]
    have hvar := cambio_varpi hx0 (h0' _ _) hx hy hu
    rw [show pesoTorre y-pesoTorre x=((pesoTorre y-y)-(pesoTorre x-x))+(y-x) by ring]
    apply (abs_add_le _ _).trans
    nlinarith only [hvar,hc,mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_right
      (show 8*u≤1 by linarith) (abs_nonneg (y-x))]
  have hB : |Q a b-P (f a) (f b)|≤2*u*t := by
    cases a <;> cases b <;> first | exact hentry _ _ | simpa [P,Q,f,masaBloque] using (show 0≤2*u*t by positivity)
  have hD : |diagonal (fun i => ∑ j,Q i j) a b-diagonal (fun i => ∑ j,P i j) (f a) (f b)|≤8*u*t+2*u^2 := by
    by_cases h : a=b
    · subst b; simpa using hline a
    · simp [h,f.injective.eq_iff]; positivity
  have hs (i : LineaT k) : signoLinea (f i)=signoLinea i := by cases i <;> rfl
  have hab (i : LineaT k) : |signoLinea i|=1 := by cases i <;> norm_num [signoLinea]
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast hk
  have hproj : |mediaSignada k a b-mediaSignada (k+1) (f a) (f b)|≤1/((k+1:ℕ):ℝ)^2 := by
    change |signoLinea a*signoLinea b/(2*k)-signoLinea (f a)*signoLinea (f b)/(2*↑(k+1:ℕ))|≤_
    rw [hs,hs]
    push_cast
    rw [show signoLinea a*signoLinea b/(2*k)-signoLinea a*signoLinea b/(2*((k:ℝ)+1)) =
      signoLinea a*signoLinea b*(1/(2*k*(k+1))) by field_simp; ring,abs_mul,abs_mul,hab,hab]
    simp only [one_mul,abs_of_pos (by positivity : 0<(1:ℝ)/(2*k*(k+1)))]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg ((k:ℝ)-1)]
  change |(_+Q a b+mediaSignada k a b)-(_+P (f a) (f b)+mediaSignada (k+1) (f a) (f b))|≤_
  rw [add_sub_add_comm,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  linarith only [hD,hB,hproj]

end Erdos725.Articulo1
