import Erdos725Articulo1.EstabilidadMarginal
import Erdos725Articulo1.HessianoMenor
import Erdos725Articulo1.CambioGreen

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def tasaMenor (C γ : ℝ) := 4*constanteGreen C γ+constanteEstabilidadP C γ
noncomputable def tasaDefectoInversa (C γ S : ℝ) :=
  2*(2*C+1)*constanteGreen C γ+(10*C*S+2*C^2+1)*normaGreenClase C γ
noncomputable def tasaGreenMenor (C γ : ℝ) :=
  2*normaGreenClase C γ*tasaDefectoInversa C γ (tasaMenor C γ)

theorem green_menor_desde_marginal {k : ℕ} (hk : 0<k)
    (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (q : Matrix (Fin k) (Fin k) ℝ)
    (e : Fin (k+1) × Fin (k+1)) (hp : p∈doublyStochastic ℝ (Fin (k+1)))
    (hq : q∈doublyStochastic ℝ (Fin k)) {C γ S : ℝ} (hC : 0≤C) (hg : 0<γ) (hS : 0≤S)
    (hm : ∀ i j,p i j≤C/(k+1:ℕ)) (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (hcl : ∀ i j, |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤(S/(k+1:ℕ))*p (e.1.succAbove i) (e.2.succAbove j))
    (hsize : 16*C≤(k+1:ℕ)) (ht : S≤(k+1:ℕ)) (hDf : 4*tasaDefectoInversa C γ S≤(k+1:ℕ)) :
    let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
    let H := normaGreenClase C γ
    IsUnit (hessianoAjustado (q.map pesoTorre)).det ∧ (∀ i, ∑ j, |greenTorre q i j|≤2*H) ∧
      ∀ i j, |greenTorre q i j-greenTorre p (f i) (f j)|≤(2*H*tasaDefectoInversa C γ S)/((k+1:ℕ):ℝ)^2 := by
  let N := ((k+1:ℕ):ℝ)
  let f := e.1.succAboveEmb.sumMap e.2.succAboveEmb
  let A := hessianoAjustado (p.map pesoTorre)
  let J := hessianoAjustado (q.map pesoTorre)
  let G := greenTorre p
  let V := G.submatrix f f
  let u := C/N
  let t := S/N
  let g := constanteGreen C γ
  let H := normaGreenClase C γ
  let D := tasaDefectoInversa C γ S
  have hN : 0<N := by dsimp [N]; positivity
  have hu0 : 0≤u := div_nonneg hC hN.le
  have hg0 : 0≤g := by dsimp [g,constanteGreen]; positivity
  have hH : 0≤H := by change 0≤1+2*g; positivity
  have hD : 0≤D := by change 0≤2*(2*C+1)*g+(10*C*S+2*C^2+1)*H; positivity
  have he := green_torre_entrada (Nat.zero_lt_succ k) hp hC hg (by linarith) hm hgap
  have gbound (i j : LineaT (k+1)) : |G i j|≤(if i=j then 1 else 0)+g/N := by
    have hh := abs_sub_le (G i j) ((1: Matrix (LineaT (k+1)) _ ℝ) i j) 0
    simp only [sub_zero] at hh
    by_cases h : i=j <;> simpa [Matrix.one_apply,h,add_comm,G,g,N] using hh.trans (add_le_add (he i j) le_rfl)
  have hvc (j : LineaT (k+1)) : ∑ i, |G i j| ≤ H := by
    apply (sum_le_sum (fun i _ => gbound i j)).trans_eq
    simp [sum_add_distrib,LineaT,Fintype.card_sum,H,g,N,normaGreenClase]; field_simp; ring
  have hvr (i : LineaT (k+1)) : ∑ j, |G i j| ≤ H := by
    apply (sum_le_sum (fun j _ => gbound i j)).trans_eq
    simp [sum_add_distrib,LineaT,Fintype.card_sum,H,g,N,normaGreenClase]; field_simp; ring
  have hV (i : LineaT k) : ∑ j, |V i j|≤H := by
    have hh := sum_le_univ_sum_of_nonneg (s:=univ.map f) (fun j => abs_nonneg (G (f i) j))
    simpa [V] using hh.trans (hvr (f i))
  have hmat := hessiano_menor_entrada hk p q e hp hq ((div_le_iff₀ hN).mpr (show C≤(1/16)*N by linarith))
    (div_nonneg hS hN.le) ((div_le_one hN).mpr ht) hm hcl
  have hA : A*G=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hg hgap).ne')
  have hne (i : LineaT k) (l : LineaT (k+1)) (hl : l∉univ.map f) : f i≠l := by
    rintro rfl; exact hl (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have hweight (i j) : |pesoTorre (p i j)|≤2*u := by
    have hx := (mem_doublyStochastic_iff_sum.mp hp).1 i j
    have hu8 : u≤1/8 := (div_le_iff₀ hN).mpr (by linarith)
    have hh := abs_sub_le (pesoTorre (p i j)) (p i j) 0
    simp only [sub_zero,abs_of_nonneg hx] at hh
    nlinarith only [hh,diferencia_peso_insercion hx (hm i j) hu8,hm i j,mul_nonneg hx (show 0≤1-2*u by linarith)]
  have hmass (i j : LineaT (k+1)) : |masaBloque (p.map pesoTorre) i j|≤2*u := by
    cases i <;> cases j <;> first | exact hweight _ _ | simp [masaBloque,hu0]
  have hsign (i : LineaT (k+1)) : |signoLinea i|=1 := by cases i <;> norm_num [signoLinea]
  have hdel (i l) (hl : l∉univ.map f) : |A (f i) l|≤(2*C+1)/N := by
    simp only [A,hessianoAjustado,Matrix.add_apply,diagonal_apply,if_neg (hne i l hl),zero_add]
    refine (abs_add_le _ _).trans ((add_le_add (hmass _ _) le_rfl).trans ?_)
    change 2*u+|signoLinea (f i)*signoLinea l/(2*N)|≤_
    rw [abs_div,abs_mul,hsign,hsign,one_mul,abs_of_pos (mul_pos (by norm_num) hN)]
    dsimp only [u]; field_simp; linarith
  have hdelG (l j) (hl : l∉univ.map f) : |G l (f j)|≤g/N := by simpa [(hne j l hl).symm] using gbound l (f j)
  have hcard : (univ.map f)ᶜ.card=2 := by simp [card_compl,Fintype.card_sum]; omega
  have hdef (i j) : |(1-J*V) i j|≤D/N^2 := by
    apply (defecto_green_retenido f A G J hA hmat hdel hdelG hvc i j).trans_eq
    rw [hcard]
    change (2:ℝ)*(((2*C+1)/N)*(g/N))+(10*(C/N)*(S/N)+2*(C/N)^2+1/N^2)*H =
      (2*(2*C+1)*g+(10*C*S+2*C^2+1)*H)/N^2
    ring
  have hsize' : (Fintype.card (LineaT k):ℝ)*(D/N^2)≤1/2 := by
    simp only [LineaT,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hN)]
    have hh : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
    nlinarith only [mul_le_mul_of_nonneg_right hh hD,mul_le_mul_of_nonneg_right hDf hN.le]
  obtain ⟨hi,hr,he'⟩ := green_desde_defecto J V hV hdef hsize'
  exact ⟨hi,hr,fun i j => (he' i j).trans_eq (by dsimp [D,H,N]; ring)⟩

end Erdos725.Articulo1
