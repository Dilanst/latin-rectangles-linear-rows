import Erdos725Articulo1.MenorLinealGreen

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def potencialGreen {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n) (a : LineaT n) :=
  greenTorre p a (.inl e.1)+greenTorre p a (.inr e.2)

noncomputable def raizMenorGreen {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n) (i j : Fin n) :=
  raizTorre (p i j*(1-p i j)*Real.exp (-greenCasillas p (i,j) e))

private theorem raiz_peso {x : ℝ} (hx : x≤1/2) : raizTorre (x*(1-x))=x := by
  unfold raizTorre
  rw [show 1-4*(x*(1-x))=(1-2*x)^2 by ring,Real.sqrt_sq (by linarith)]
  ring

private theorem resto_raiz_green {p u v G : ℝ} (hp : 0≤p) (hpu : p≤u) (hu : u≤1/32)
    (hv : v≤1/8) (hG : |G|≤4*v) :
    |raizTorre (p*(1-p)*Real.exp (-G))-p*(1-G)|≤p*((8*v+33*u)*(4*v)) := by
  let x := p*(1-p)
  have hpos : 0≤x := mul_nonneg hp (by linarith)
  have hx : x≤p := by dsimp [x]; nlinarith only [sq_nonneg p]
  have hv0 : 0≤v := by linarith only [abs_nonneg G,hG]
  have hu0 := hp.trans hpu
  have hr := resto_torre_lipschitz hpos (hx.trans hpu) hu (s:=-G) (t:=0) (R:=4*v)
    (by simpa using hG) (by simp; positivity) (by linarith)
  simp only [Real.exp_zero,mul_one,mul_zero,sub_zero,abs_neg] at hr
  rw [show raizTorre x=p from raiz_peso (by linarith)] at hr
  have hb : |(x-p)*G|≤p*(u*(4*v)) := by
    rw [show x-p= -(p^2) by dsimp [x]; ring,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    have hps : p^2≤p*u := by nlinarith only [mul_le_mul_of_nonneg_left hpu hp]
    exact (mul_le_mul hps hG (abs_nonneg _) (mul_nonneg hp (hp.trans hpu))).trans_eq (by ring)
  change |raizTorre (x*Real.exp (-G))-p*(1-G)|≤_
  rw [show raizTorre (x*Real.exp (-G))-p*(1-G)=((raizTorre (x*Real.exp (-G))-x*(-G))-p)-(x-p)*G by ring]
  apply (abs_sub _ _).trans
  have hb' := mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity : 0≤2*(4*v)+32*u))
    hG (abs_nonneg _) (by positivity : 0≤p*(2*(4*v)+32*u))
  nlinarith only [hr,hb,hb']

/-- La raíz no lineal en los potenciales desplazados de Green conserva la ecuación
estacionaria exacta en las casillas que siguen presentes. -/
theorem ecuacion_raiz_menor_green {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) (z y : Fin n → ℝ)
    (he : ∀ i j, p i j*(1-p i j)=w i j*Real.exp (z i+y j)) (e : Fin n × Fin n) (i j : Fin n)
    {u v : ℝ} (h0 : 0≤p i j) (hp : p i j≤u) (hu : u≤1/32) (hv : v≤1/8)
    (hG : |greenCasillas p (i,j) e|≤4*v) :
    let q := raizMenorGreen p e i j
    0≤q ∧ q<1/2 ∧ q*(1-q)=w i j*Real.exp ((z i-potencialGreen p e (.inl i))+(y j-potencialGreen p e (.inr j))) := by
  let x := p i j*(1-p i j)
  let G := greenCasillas p (i,j) e
  have hG1 : |-G|≤1 := by rw [abs_neg]; linarith
  have hG2 : Real.exp (-G) ≤ 2 := by
    have hh := Real.abs_exp_sub_one_le hG1
    rw [abs_neg] at hh
    linarith [(abs_le.mp hh).2]
  have hx0 : 0≤x := mul_nonneg h0 (by linarith)
  have hx1 : x≤u := by dsimp [x]; nlinarith only [hp,sq_nonneg (p i j)]
  have ht : x*Real.exp (-G)≤1/16 := by
    have hh := mul_le_mul hx1 hG2 (Real.exp_pos _).le (h0.trans hp)
    linarith
  obtain ⟨hlo,hhi,hroot,_⟩ := raiz_torre_datos (mul_nonneg hx0 (Real.exp_pos _).le) ht
  change 0≤raizTorre (x*Real.exp (-G)) ∧ _ ∧ _
  refine ⟨hlo,hhi,?_⟩
  change raizTorre (x*Real.exp (-G))*(1-raizTorre (x*Real.exp (-G)))=_
  rw [hroot,show x=w i j*Real.exp (z i+y j) from he i j,mul_assoc,← Real.exp_add]
  congr 2
  dsimp [G,greenCasillas,potencialGreen]
  ring

/-- Control relativo de la primera aproximación estacionaria en cada casilla retenida. -/
theorem cota_raiz_menor_green {n : ℕ} (hn : 0<n) {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin n)) {C γ : ℝ} (hC : 0≤C) (hg : 0<γ)
    (hsize : 32*C≤n) (hGreen : 8*constanteGreen C γ≤n) (hm : ∀ i j, p i j≤C/n)
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (e : Fin n × Fin n) (i j : Fin n) (hi : i≠e.1) (hj : j≠e.2) :
    let g := constanteGreen C γ
    |raizMenorGreen p e i j-aproximacionMenorGreen p e i j|≤p i j*((8*g+33*C)*(4*g)/(n:ℝ)^2) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  let v := constanteGreen C γ/(n:ℝ)
  have hgreen := green_torre_entrada hn hp hC hg (by linarith) hm hgap
  have hG : |greenCasillas p (i,j) e|≤4*v := green_casillas_disjuntas hgreen (i,j) e hi hj
  apply (resto_raiz_green ((mem_doublyStochastic_iff_sum.mp hp).1 i j) (hm i j)
    ((div_le_iff₀ hn0).mpr (by linarith)) (show v≤1/8 from (div_le_iff₀ hn0).mpr (by linarith)) hG).trans_eq
  dsimp [v]
  ring

private theorem margen_de_dos_aproximaciones {n : ℕ} (p a b : Fin n → ℝ) (c : Fin n)
    (hp : ∀ i, 0≤p i) (hs : ∑ i, p i=1) {F B : ℝ} (hF : 0≤F)
    (hab : ∀ i, i≠c → |a i-b i|≤p i*F) (hb : |(∑ i ∈ univ.erase c, b i)-1|≤B) :
    |(∑ i ∈ univ.erase c, a i)-1|≤B+F := by
  apply (abs_sub_le _ (∑ i ∈ univ.erase c, b i) _).trans
  rw [← sum_sub_distrib]
  have hsum : (∑ i ∈ univ.erase c, p i)≤1 := by
    have H := sum_erase_add (s:=univ) p (mem_univ c)
    rw [hs] at H
    linarith only [H,hp c]
  have hle : |∑ i ∈ univ.erase c, (a i-b i)| ≤ F := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi => hab i (mem_erase.mp hi).1)).trans ?_)
    rw [← sum_mul]
    simpa using mul_le_mul_of_nonneg_right hsum hF
  linarith only [hle,hb]

theorem margenes_raiz_menor_green {n : ℕ} (hn : 0<n) {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin n)) {C γ : ℝ} (hC : 0≤C) (hg : 0<γ)
    (hsize : 32*C≤n) (hGreen : 8*constanteGreen C γ≤n) (hm : ∀ i j, p i j≤C/n)
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (e : Fin n × Fin n) :
    let g := constanteGreen C γ
    let B := (2*C^2+16*C*g+(8*g+33*C)*(4*g))/(n:ℝ)^2
    (∀ i, i≠e.1 → |(∑ j ∈ univ.erase e.2, raizMenorGreen p e i j)-1|≤B) ∧
      ∀ j, j≠e.2 → |(∑ i ∈ univ.erase e.1, raizMenorGreen p e i j)-1|≤B := by
  have hG : 0≤constanteGreen C γ := by dsimp [constanteGreen]; positivity
  have hE : 0≤(8*constanteGreen C γ+33*C)*(4*constanteGreen C γ)/(n:ℝ)^2 := by positivity
  have h := cota_raiz_menor_green hn hp hC hg hsize hGreen hm hgap e
  obtain ⟨hbr,hbc⟩ := margenes_menor_green hn hp hC hg (by linarith) hm hgap e
  obtain ⟨hpos,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  dsimp only
  rw [add_div]
  exact ⟨fun i hi => margen_de_dos_aproximaciones (p i) _ _ e.2 (hpos i) (hr i) hE
    (fun j hj => h i j hi hj) (hbr i hi),fun j hj => margen_de_dos_aproximaciones
    (fun i => p i j) _ _ e.1 (fun i => hpos i j) (hc j) hE (fun i hi => h i j hi hj) (hbc j hj)⟩

end Erdos725.Articulo1
