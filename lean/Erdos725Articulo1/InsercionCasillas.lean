import Erdos725Articulo1.MenoresCasillas

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Las condiciones sobre la máscara antes de fijar una o dos casillas [casillas.tex:3–6]. -/
def MascaraRegularClase {n : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M]
    (ℓ : ℕ) (M0 γ : ℝ) : Prop :=
  (∀ i, (univ.filter (M i)).card = ℓ) ∧ (∀ j, (univ.filter fun i => M i j).card = ℓ) ∧
    (n:ℝ)/ℓ ≤ M0 ∧ ‖(1/(ℓ:ℝ)) • matriz M - U n‖ ≤ 1-γ

/-- Insumos cuantitativos abiertos de inserción. Los dos exponenciales contienen,
respectivamente, el resto de inserción y la diferencia de las correcciones g_T
[casillas.tex:39–54]. El entero k es el orden del menor doble. -/
def DatosInsercionCasillas : Prop :=
  ∀ M0 γ : ℝ, 1 ≤ M0 → 0 < γ → γ ≤ 1 → ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ k ℓ : ℕ, n0 ≤ k+2 → ∀ (M : Fin (k+2) → Fin (k+2) → Prop) [DecidableRel M],
      MascaraRegularClase M ℓ M0 γ →
      let N : ℝ := k+2
      (∀ i j, M i j → ∃ a r u : ℝ, |a| ≤ C/N ∧ |r| ≤ C/N^2 ∧ |u| ≤ C/N ∧
        (matriz (MenorCasilla M i j)).permanent/(matriz M).permanent =
          ((1+a)/ℓ)*Real.exp r*Real.exp u) ∧
      (∀ i j, M i j → ∀ x y, M (i.succAbove x) (j.succAbove y) →
        ∃ G a b v u : ℝ, |G| ≤ C/N ∧ |a| ≤ C/N ∧ |b| ≤ C/N ∧ |v| ≤ C/N^2 ∧ |u| ≤ C/N ∧
        (matriz (MenorCasilla (MenorCasilla M i j) x y)).permanent/(matriz M).permanent =
          ((1-G+a+b+v)/(ℓ:ℝ)^2)*Real.exp u)

private theorem exp_insercion {N C z p d u : ℝ} (hn : 1 ≤ N) (hC : 0 ≤ C)
    (hl : 2*C ≤ N) (hd : |d| ≤ 4*C/N) (hu : |u| ≤ 2*C/N)
    (hz : z = ((1+d)/p)*Real.exp u) :
    ∃ θ : ℝ, |θ| ≤ (4*C*Real.exp 1+4*C)/N ∧ z = (1+θ)/p := by
  have hn0 : 0 < N := zero_lt_one.trans_le hn
  have hu' : |u| ≤ 1 := hu.trans ((div_le_one hn0).mpr hl)
  have hdiff : |Real.exp u - 1| ≤ 2*|u| := by
    simpa only [Real.norm_eq_abs] using (Real.abs_exp_sub_one_le hu')
  have hsum := abs_add_le (d*Real.exp u) (Real.exp u-1)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at hsum
  have hE : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr ((le_abs_self u).trans hu')
  refine ⟨(1+d)*Real.exp u-1, ?_, ?_⟩
  · rw [show (1+d)*Real.exp u-1 = d*Real.exp u+(Real.exp u-1) by ring]
    calc
      _ ≤ _ := hsum
      _ ≤ (4*C/N)*Real.exp 1 + 2*(2*C/N) :=
        add_le_add (mul_le_mul hd hE (Real.exp_pos _).le (by positivity))
          (hdiff.trans (by linarith))
      _ = _ := by ring
  · rw [hz]
    ring

/-- Eliminación del error de inserción con una constante común para los dos tamaños
[casillas.tex:39–54]. Los insumos analíticos aparecen como argumento de la implicación. -/
theorem hipCasillas_de_insercion (hI : DatosInsercionCasillas) : HipCasillas := by
  intro M0 γ hM hγ hγ'
  obtain ⟨n0,C,hC,h⟩ := hI M0 γ hM hγ hγ'
  refine ⟨max 2 (max n0 ⌈2*C⌉₊),4*C*Real.exp 1+4*C,?_⟩
  intro n ℓ hn M inst hf hc hd hs
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      let N : ℝ := k+2
      have hn1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) k]
      have hnpos : 0 < N := zero_lt_one.trans_le hn1
      have hnsize : 2*C ≤ N := (Nat.le_ceil _).trans (by
        dsimp [N]
        exact_mod_cast (show ⌈2*C⌉₊ ≤ k+2 by omega))
      have hsmall : C/N^2 ≤ C/N := div_le_div_of_nonneg_left hC hnpos (by nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hn1)])
      obtain ⟨h1,h2⟩ := h k ℓ (by omega) M ⟨hf,hc,hd,hs⟩
      constructor
      · intro i j hij
        obtain ⟨a,r,u,ha,hr,hu,hq⟩ := h1 i j hij
        have he : |r+u| ≤ 2*C/N := (abs_add_le _ _).trans (by
          change |r| ≤ C/N^2 at hr
          change |u| ≤ C/N at hu
          rw [mul_div_assoc]
          linarith)
        rw [prob_casilla_eq_cociente hij]
        have hz : (matriz (MenorCasilla M i j)).permanent/(matriz M).permanent = ((1+a)/ℓ)*Real.exp (r+u) := by
          rw [hq,Real.exp_add,mul_assoc]
        have hres := exp_insercion hn1 hC hnsize (d:=a) (by
          change |a| ≤ C/N at ha
          exact ha.trans (div_le_div_of_nonneg_right (by linarith) hnpos.le)) he hz
        simpa [N,add_assoc] using hres
      · intro i j i' j' hij hij' hi hj
        rcases i.eq_self_or_eq_succAbove i' with he | ⟨x,hx⟩
        · exact (hi he.symm).elim
        rcases j.eq_self_or_eq_succAbove j' with he | ⟨y,hy⟩
        · exact (hj he.symm).elim
        subst i'
        subst j'
        obtain ⟨G,a,b,v,u,hG,ha,hb,hv,hu,hq⟩ := h2 i j hij x y hij'
        rw [prob_dos_casillas_eq_cociente hij hij']
        have herr : |-G+a+b+v| ≤ 4*C/N := by
          calc
            _ ≤ |G|+|a|+|b|+|v| := by
              have h1' := abs_add_le (-G) a
              rw [abs_neg] at h1'
              linarith [abs_add_le (-G+a) b,abs_add_le (-G+a+b) v]
            _ ≤ _ := by change |G| ≤ C/N at hG; change |a| ≤ C/N at ha; change |b| ≤ C/N at hb
                        change |v| ≤ C/N^2 at hv
                        rw [mul_div_assoc]
                        linarith
        have hres := exp_insercion hn1 hC hnsize herr
          (hu.trans (div_le_div_of_nonneg_right (by linarith : C ≤ 2*C) hnpos.le)) (by
            rw [hq]
            ring : (matriz (MenorCasilla (MenorCasilla M i j) x y)).permanent/(matriz M).permanent =
              ((1+(-G+a+b+v))/(ℓ:ℝ)^2)*Real.exp u)
        simpa [N,add_assoc] using hres

end Erdos725.Articulo1
