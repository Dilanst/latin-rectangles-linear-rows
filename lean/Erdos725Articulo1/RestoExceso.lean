import Erdos725Articulo1.CorteF3
import Erdos725Articulo1.TruncacionClases

open Finset PowerSeries

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def baseExceso (v : ι→ι→ℝ) :=
  (∑ a, (-3/4:ℝ)*v a a^2)+(∑ a, ∑ b, ((1/3:ℝ)*v a b^3+(1/2:ℝ)*v a a*v a b*v b b))

noncomputable def cubicaDiagonal (v : ι→ι→ℝ) := ∑ a, (5/6:ℝ)*v a a^3

omit [DecidableEq ι] in
theorem cota_cubica_diagonal {K : ℕ} (hK : 0<K) (hcard : Fintype.card ι=2*K)
    (v : ι→ι→ℝ) {a : ℝ} (h : ∀ i, |v i i|≤a/K) :
    |cubicaDiagonal v| ≤ (5*a^3/3)/(K:ℝ)^2 := by
  have hn : 0<(K:ℝ) := by exact_mod_cast hK
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i : ι, (5/6:ℝ)*(a/K)^3 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5/6),abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h i) _) (by norm_num)
    _ = _ := by simp only [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]; field_simp; ring

theorem F3_desde_cotas {K N : ℕ} (hK : 0<K) (hcard : Fintype.card ι=2*K) (hN : 3≤N)
    (D : ι→ι→PowerSeries ℝ) (v : ι→ι→ℝ) {r L a B : ℝ} (hr : 1≤r) (hL : 0≤L)
    (hc : Real.exp 1*(N:ℝ)*(L/K)≤1/2)
    (hcl : ∀ j : ℕ, 0<j → Mayorada r (claseExceso (fun i j => X*D i j) j) (((j:ℝ)*(L/K))^j/2))
    (h1 : valorSerie (claseExceso (fun i j => X*D i j) 1)=baseExceso v-cubicaDiagonal v)
    (hv : ∀i, |v i i|≤a/K)
    (hw : |valorSerie (serieDiagramas (univ : Finset ι).toList D)-
      sumaInicial (serieDiagramas (univ : Finset ι).toList D) N|≤B)
    (htail : B+((L/K)/2)/r^N≤(L/K)^3) :
    let W := valorSerie (serieDiagramas (univ : Finset ι).toList D)
    let E := sumaInicial (claseExceso (fun i j => X*D i j) 2) N
    |W-1-baseExceso v+cubicaDiagonal v-E| ≤ 28*L^3/(K:ℝ)^3 ∧
      |W-(1+baseExceso v)| ≤ (5*a^3/3+2*L^2+28*L^3)/(K:ℝ)^2 := by
  let t := N-3
  have ht : t+3=N := by dsimp [t]; omega
  have hn : 0<(K:ℝ) := by exact_mod_cast hK
  have ha : 0≤L/(K:ℝ) := div_nonneg hL hn.le
  have hc' : Real.exp 1*((t:ℝ)+3)*(L/K)≤1/2 := by
    rw [show (t:ℝ)+3=(N:ℝ) by exact_mod_cast ht]; exact hc
  have hh := resto_F3 D t hr ha hc' hcl (by simpa only [ht] using hw)
  dsimp only at hh ⊢
  rw [ht,h1] at hh
  let W := valorSerie (serieDiagramas (univ : Finset ι).toList D)
  let E := sumaInicial (claseExceso (fun i j => X*D i j) 2) N
  have h3 : |W-1-baseExceso v+cubicaDiagonal v-E|≤28*L^3/(K:ℝ)^3 := by
    change |W-1-(baseExceso v-cubicaDiagonal v)-E| ≤ _ at hh
    rw [show W-1-baseExceso v+cubicaDiagonal v-E = W-1-(baseExceso v-cubicaDiagonal v)-E by ring]
    apply hh.trans
    calc
      _ = (B+(L/K/2)/r^N)+(3*(L/K))^3 := by ring
      _ ≤ (L/K)^3+(3*(L/K))^3 := add_le_add htail le_rfl
      _ = _ := by ring
  refine ⟨h3,?_⟩
  have h2 := (hcl 2 (by decide)).inicial hr N
  have hz : |E|≤2*L^2/(K:ℝ)^2 := by convert h2 using 1; push_cast; ring
  have hd := cota_cubica_diagonal hK hcard v hv
  have hN1 : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hr3 : 28*L^3/(K:ℝ)^3≤28*L^3/(K:ℝ)^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hN1)
  calc
    |W-(1+baseExceso v)| = |(W-1-baseExceso v+cubicaDiagonal v-E) + E + -cubicaDiagonal v| := by congr 1; ring
    _ ≤ (|(W-1-baseExceso v+cubicaDiagonal v-E)| + |E|) + |cubicaDiagonal v| := by
      rw [← abs_neg (cubicaDiagonal v)]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add (h3.trans hr3) hz) hd).trans_eq (by ring)

end Erdos725.Articulo1.Diagramas
