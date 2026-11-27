import Erdos725Articulo1.RaizMenorGreen
import Erdos725Articulo1.InversaInsercion

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def cotaDefectoGreen (C γ : ℝ) :=
  let g := constanteGreen C γ
  2*C^2+16*C*g+(8*g+33*C)*(4*g)

noncomputable def dirMenorGreen {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (e : Fin (k+1) × Fin (k+1)) : Matrix (Fin k) (Fin k) ℝ :=
  of fun i j =>
    let a := p (e.1.succAbove i) (e.2.succAbove j)
    a*(1-a)*Real.exp (-greenCasillas p (e.1.succAbove i,e.2.succAbove j) e)

private theorem suma_retenida {k : ℕ} (e : Fin (k+1)) (F : Fin (k+1)→ℝ) :
    ∑ j, F (e.succAbove j) = ∑ j ∈ univ.erase e, F j := by
  linarith only [Fin.sum_univ_succAbove F e,sum_erase_add (s:=univ) F (mem_univ e)]

/-- Datos cuantitativos del sistema de masas trasladado por el Green del padre. -/
theorem datos_para_equilibrar {k : ℕ} {p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) {C γ : ℝ} (hC : 0≤C) (hg : 0<γ)
    (hsize : 32*C≤(k+1:ℕ)) (hGreen : 8*constanteGreen C γ≤(k+1:ℕ)) (hm : ∀ i j, p i j≤C/(k+1:ℕ))
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (e : Fin (k+1) × Fin (k+1)) :
    let N := ((k+1:ℕ):ℝ)
    let P := p.submatrix e.1.succAbove e.2.succAbove
    let X := dirMenorGreen p e
    (∀ i j, 0≤X i j ∧ X i j≤2*P i j) ∧ (∀ i, ∑ j, masaBloque X i j≤2) ∧
      (∀ i, ∑ j, |masaBloque X i j-masaBloque P i j|≤(8*constanteGreen C γ+C)/N) ∧
      ∀ i, |(∑ j, raizTorre (masaBloque X i j))-1|≤cotaDefectoGreen C γ/N^2 := by
  let N := ((k+1:ℕ):ℝ)
  let u := C/N
  let v := constanteGreen C γ/N
  let X := dirMenorGreen p e
  let P := p.submatrix e.1.succAbove e.2.succAbove
  have hn : 0<N := by dsimp [N]; positivity
  have hv0 : 0≤v := by dsimp [v,constanteGreen]; positivity
  have hu0 : 0≤u := div_nonneg hC hn.le
  have hs : u≤1/32 := (div_le_iff₀ hn).mpr (by linarith)
  have hs' : v≤1/8 := (div_le_iff₀ hn).mpr (by linarith)
  have hg0 := green_torre_entrada (Nat.zero_lt_succ k) hp hC hg (by linarith) hm hgap
  have hval (i j : Fin k) : |greenCasillas p (e.1.succAbove i,e.2.succAbove j) e|≤4*v :=
    green_casillas_disjuntas hg0 _ e (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  have hentry (i j : Fin k) : 0≤X i j ∧ X i j≤2*P i j ∧ |X i j-P i j|≤P i j*(8*v+u) := by
    let a := P i j
    let s := -greenCasillas p (e.1.succAbove i,e.2.succAbove j) e
    have hp0 : 0≤a := nonneg_of_mem_doublyStochastic hp
    have hp1 : a≤u := hm _ _
    have hp2 : 0≤1-a := by linarith
    have hs0 : |s|≤4*v := by simpa [s] using hval i j
    have hE := Real.abs_exp_sub_one_le (hs0.trans (by linarith : 4*v≤1))
    have hE2 : Real.exp s≤2 := by linarith [(abs_le.mp hE).2]
    change 0≤a*(1-a)*Real.exp s ∧ a*(1-a)*Real.exp s≤2*a ∧ _
    constructor
    · positivity
    constructor
    · nlinarith only [mul_le_mul (show a*(1-a)≤a by nlinarith only [sq_nonneg a]) hE2 (Real.exp_pos _).le hp0]
    change |a*(1-a)*Real.exp s-a|≤a*(8*v+u)
    rw [show a*(1-a)*Real.exp s-a=a*((1-a)*(Real.exp s-1)-a) by ring,abs_mul,abs_of_nonneg hp0]
    apply mul_le_mul_of_nonneg_left _ hp0
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hp2,abs_of_nonneg hp0]
    nlinarith only [hE,hs0,hp1,mul_nonneg hp0 (abs_nonneg (Real.exp s-1))]
  have hPsum := (margenes_iniciales (r:=1) rfl e.1.succAboveEmb e.2.succAboveEmb hp hm).2.1
  have hB (i j : LineaT k) : masaBloque X i j≤2*masaBloque P i j ∧
      |masaBloque X i j-masaBloque P i j| ≤ masaBloque P i j*(8*v+u) := by
    cases i <;> cases j <;> first | exact (hentry _ _).2 | simp [masaBloque]
  have hG := margenes_raiz_menor_green (Nat.zero_lt_succ k) hp hC hg hsize hGreen hm hgap e
  refine ⟨fun i j => ⟨(hentry i j).1,(hentry i j).2.1⟩,?_,?_,?_⟩
  · intro i
    calc
      _ ≤ ∑ j, 2*masaBloque P i j := sum_le_sum fun j _ => (hB i j).1
      _ ≤ _ := by
        rw [← mul_sum]
        have h : ∑ j, masaBloque P i j≤1 := hPsum i
        linarith only [h]
  · intro i
    calc
      _ ≤ ∑ j, masaBloque P i j*(8*v+u) := sum_le_sum fun j _ => (hB i j).2
      _ = (∑ j, masaBloque P i j)*(8*v+u) := (sum_mul _ _ _).symm
      _ ≤ 1*(8*v+u) := mul_le_mul_of_nonneg_right (hPsum i) (by positivity)
      _ = _ := by dsimp [u,v,N]; ring
  · intro i
    have hzero : raizTorre 0=0 := by norm_num [raizTorre]
    cases i with
    | inl i =>
      have h := hG.1 (e.1.succAbove i) (Fin.succAbove_ne _ _)
      rw [← suma_retenida] at h
      simpa [X,dirMenorGreen,masaBloque,Fintype.sum_sum_type,raizMenorGreen,cotaDefectoGreen,hzero] using h
    | inr j =>
      have h := hG.2 (e.2.succAbove j) (Fin.succAbove_ne _ _)
      rw [← suma_retenida] at h
      simpa [X,dirMenorGreen,masaBloque,Fintype.sum_sum_type,raizMenorGreen,cotaDefectoGreen,hzero] using h

end Erdos725.Articulo1
