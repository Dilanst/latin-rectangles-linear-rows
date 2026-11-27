import Erdos725Articulo1.DatosMenorGreen
import Erdos725Articulo1.EquilibraInsercion

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def constanteEstabilidadP (C γ : ℝ) :=
  let g := constanteGreen C γ
  24*normaGreenClase C γ*cotaDefectoGreen C γ+(8*g+33*C)*(4*g)

private theorem umbral_punto_menor {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    let g := constanteGreen C γ
    let H := normaGreenClase C γ
    let D := cotaDefectoGreen C γ
    let B := 8*g+C
    ∃ k0 : ℕ, ∀ k : ℕ, k0≤k → let N := ((k+1:ℕ):ℝ)
      0<k ∧ 64*C≤N ∧ 8*g≤N ∧ ((9*C+2)/N)*H≤1/4 ∧
      4*H*(D/N^2)≤1/2 ∧ (4*(8*H*(D/N^2)+32*(2*C/N))+2*(B/N))*H≤1/4 := by
  let g := constanteGreen C γ
  let H := normaGreenClase C γ
  let D := cotaDefectoGreen C γ
  let B := 8*g+C
  have hg0 : 0≤g := by dsimp [g,constanteGreen]; positivity
  have hH : 0≤H := by change 0≤1+2*g; positivity
  have hD : 0≤D := by change 0≤2*C^2+16*C*g+(8*g+33*C)*(4*g); positivity
  have hB : 0≤B := by dsimp [B]; positivity
  let L := 1+64*C+8*g+4*((9*C+2)*H)+8*H*D+4*((4*(8*H*D+64*C)+2*B)*H)
  obtain ⟨k0,hk0⟩ := exists_nat_ge L
  refine ⟨k0,?_⟩
  intro k hk
  let N := ((k+1:ℕ):ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  have hN1 : 1≤N := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hK : L≤(k:ℝ) := hk0.trans (by exact_mod_cast hk)
  have hL : L≤N := by dsimp [N]; push_cast; linarith
  have hpos1 : 0≤4*((9*C+2)*H) := by positivity
  have hpos2 : 0≤8*H*D := by positivity
  have hpos3 : 0≤4*((4*(8*H*D+64*C)+2*B)*H) := by positivity
  have h0 : 0<k := by
    have h : 0<(k:ℝ) := by dsimp [L] at hK; linarith only [hK,hC,hg0,hpos1,hpos2,hpos3]
    exact_mod_cast h
  have hrest : D/N^2≤D/N := div_le_div_of_nonneg_left hD hN (by nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN1)])
  dsimp only
  change 0<k ∧ 64*C≤N ∧ 8*g≤N ∧ _ ∧ _ ∧ _
  dsimp [L] at hL
  refine ⟨h0,by linarith only [hL,hC,hg0,hpos1,hpos2,hpos3],by linarith only [hL,hC,hg0,hpos1,hpos2,hpos3],?_⟩
  refine ⟨?_,?_,?_⟩
  · change ((9*C+2)/N)*H≤_
    rw [div_mul_eq_mul_div,div_le_iff₀ hN]
    linarith only [hL,hC,hg0,hpos1,hpos2,hpos3]
  · change 4*H*(D/N^2)≤_
    apply (mul_le_mul_of_nonneg_left hrest (by positivity : 0≤4*H)).trans
    rw [← mul_div_assoc,div_le_iff₀ hN]
    linarith only [hL,hC,hg0,hpos1,hpos2,hpos3]
  · change (4*(8*H*(D/N^2)+32*(2*C/N))+2*(B/N))*H≤_
    calc
      _ ≤ (4*(8*H*(D/N)+32*(2*C/N))+2*(B/N))*H := by gcongr
      _ = ((4*(8*H*D+64*C)+2*B)*H)/N := by ring
      _ ≤ _ := (div_le_iff₀ hN).mpr (by linarith only [hL,hC,hg0,hpos1,hpos2,hpos3])

/-- Estabilidad de la marginal estacionaria en un menor simple. El umbral y la constante
son comunes a todo punto de la clase y a todas las casillas retenidas. -/
theorem estabilidad_marginal_menor {C γ : ℝ} (hC : 0≤C) (hg : 0<γ) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0≤k → ∀ (w p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ), PuntoTorre w p →
      (∀ i j, p i j≤C/(k+1:ℕ)) →
      (∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) →
      ∀ e : Fin (k+1) × Fin (k+1), ∃ q : Matrix (Fin k) (Fin k) ℝ,
        PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q ∧
        (∀ q', PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q' → q'=q) ∧
        (∀ i j, |q i j-aproximacionMenorGreen p e (e.1.succAbove i) (e.2.succAbove j)|≤
          p (e.1.succAbove i) (e.2.succAbove j)*(constanteEstabilidadP C γ/((k+1:ℕ):ℝ)^2)) ∧
        (∃ ξ : LineaT k→ℝ, ‖ξ‖≤2*normaGreenClase C γ*cotaDefectoGreen C γ/((k+1:ℕ):ℝ)^2 ∧
          ∀ i j, q i j*(1-q i j)=dirMenorGreen p e i j*Real.exp (ξ (.inl i)+ξ (.inr j))) := by
  obtain ⟨k0,hh⟩ := umbral_punto_menor hC hg
  refine ⟨k0,?_⟩
  intro k hk w p hpt hm hgap e
  obtain ⟨hpk,h64,h8,hJ,hR,hz⟩ := hh k hk
  let N := ((k+1:ℕ):ℝ)
  let g := constanteGreen C γ
  let H := normaGreenClase C γ
  let D := cotaDefectoGreen C γ
  let B := 8*g+C
  let X := dirMenorGreen p e
  let P := p.submatrix e.1.succAbove e.2.succAbove
  have hN : 0<N := by dsimp [N]; positivity
  have hG : 0≤g := by dsimp [g,constanteGreen]; positivity
  have hH : 0≤H := by change 0≤1+2*g; positivity
  have hD : 0≤D := by change 0≤2*C^2+16*C*g+(8*g+33*C)*(4*g); positivity
  obtain ⟨hp,_,z,y,heq⟩ := hpt
  obtain ⟨hX,hS,hB,hM⟩ := datos_para_equilibrar hp hC hg (by linarith) h8 hm hgap e
  obtain ⟨T,hT,herr⟩ := inversa_menor_estacionario hpk hp e.1.succAboveEmb e.2.succAboveEmb hC hg (by linarith) hm hgap
  obtain ⟨q,ξ,hq,hξ,hval⟩ := equilibra_masas_raiz hpk P X T (ε:=2*C/N) (d:=D/N^2) (b:=B/N) (H:=H)
    (by positivity) hH (by dsimp [B]; positivity) (by positivity) ((div_le_iff₀ hN).mpr (by linarith))
    (fun i j => (hX i j).1) (fun i j => (hX i j).2.trans (by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hm _ _) (by norm_num)))
    hS hB hM hT (fun i => (herr i).trans hJ) hR hz
  have hpoint : PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q := by
    refine ⟨hq,fun i j => (hval i j).1,
      fun i => z (e.1.succAbove i)-potencialGreen p e (.inl (e.1.succAbove i))+ξ (.inl i),
      fun j => y (e.2.succAbove j)-potencialGreen p e (.inr (e.2.succAbove j))+ξ (.inr j),?_⟩
    intro i j
    rw [(hval i j).2.1]
    simp only [X,dirMenorGreen,Matrix.of_apply,Matrix.submatrix_apply,heq,mul_assoc,← Real.exp_add]
    congr 2
    dsimp [greenCasillas,potencialGreen]; ring
  refine ⟨q,hpoint,fun q' hh => punto_torre_unico hh hpoint,?_,ξ,hξ.trans_eq (by dsimp [D,N,H]; ring),fun i j => (hval i j).2.1⟩
  intro i j
  have hlin := cota_raiz_menor_green (Nat.zero_lt_succ k) hp hC hg (by linarith) h8 hm hgap e
    (e.1.succAbove i) (e.2.succAbove j) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  have hqerr := mul_le_mul_of_nonneg_left (hX i j).2 (show 0≤12*H*(D/N^2) by positivity)
  apply (abs_sub_le _ (raizTorre (X i j)) _).trans
  apply (add_le_add ((hval i j).2.2.trans hqerr) hlin).trans_eq
  dsimp [P,H,D,N,constanteEstabilidadP]
  ring

end Erdos725.Articulo1
