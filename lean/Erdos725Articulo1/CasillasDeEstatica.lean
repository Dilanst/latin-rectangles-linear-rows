import Erdos725Articulo1.CocienteEstatico
import Erdos725Articulo1.PuntoTorre

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private theorem recupera_cociente_mascara {k K r : ℕ} (hK : K=k+r) (A : Matrix (Fin K) (Fin K) ℝ)
    (f g : Fin k ↪ Fin K) {ℓ : ℝ} (hl : 0<ℓ) :
    let D := (1/ℓ) • A
    0<D.permanent → 0<(D.submatrix f g).permanent →
    (A.submatrix f g).permanent/A.permanent =
      Real.exp (Real.log (D.submatrix f g).permanent-Real.log D.permanent)/ℓ^r := by
  let D := (1/ℓ) • A
  change 0<D.permanent → 0<(D.submatrix f g).permanent → _
  intro hD hP
  change 0<D.permanent at hD
  change 0<(D.submatrix f g).permanent at hP
  change _=Real.exp (Real.log (D.submatrix f g).permanent-Real.log D.permanent)/ℓ^r
  rw [Real.exp_sub,Real.exp_log hP,Real.exp_log hD]
  have hP' : D.submatrix f g=(1/ℓ) • A.submatrix f g := rfl
  rw [hP',Matrix.permanent_smul,show D.permanent=(1/ℓ)^K*A.permanent by simp [D,Matrix.permanent_smul]]
  simp only [Fintype.card_fin]
  rw [show (1/ℓ)^K=(1/ℓ)^k*(1/ℓ)^r by rw [hK,pow_add]]
  have hA : 0<A.permanent := by
    have hx : 0<(1/ℓ)^K*A.permanent := by simpa [D,Matrix.permanent_smul] using hD
    exact pos_of_mul_pos_right hx (by positivity)
  field_simp [hl.ne',hA.ne']
  rw [mul_assoc,← mul_pow,one_div_mul_cancel hl.ne',one_pow,mul_one]

/-- El control estático de cada menor produce la estimación de cualquier menor de la máscara,
de codimensión uno o dos, con el factor exacto del grado. -/
theorem cociente_regular_de_estatica (hL : HipLestrella) {M₀ γ : ℝ}
    (hM : 1≤M₀) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N : ℕ, ∃ C : ℝ, ∀ {k K r ℓ : ℕ}, N≤K → K=k+r → r≤2 → 0<ℓ →
      ∀ (M : Fin K → Fin K → Prop) [DecidableRel M], MascaraRegularClase M ℓ M₀ γ →
        ∀ f g : Fin k ↪ Fin K, ∃ θ : ℝ, |θ|≤C/K ∧
          ((matriz M).submatrix f g).permanent/(matriz M).permanent=(1+θ)/(ℓ:ℝ)^r := by
  obtain ⟨N,E,hE,h⟩ := log_permanente_menor_clase hL hM hγ hg
  refine ⟨max 1 (max N ⌈E⌉₊),2*E,?_⟩
  intro k K r ℓ hN hK hr hl M inst hcl f g
  let D := (1/(ℓ:ℝ)) • matriz M
  have hd : D ∈ doublyStochastic ℝ (Fin K) := regular_biestocastica M hl hcl.1 hcl.2.1
  have hK0 : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have hE0 : E≤(K:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈E⌉₊≤K by omega))
  have hbase : 1/(ℓ:ℝ) ≤ M₀/K := (le_div_iff₀ hK0).mpr (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using hcl.2.2.1)
  have hu (i j : Fin K) : D i j≤M₀/K := by
    have hn : 0≤M₀/K := div_nonneg (zero_le_one.trans hM) hK0.le
    by_cases hij : M i j
    · simpa [D,matriz,hij] using hbase
    · simpa [D,matriz,hij] using hn
  obtain ⟨hp,he⟩ := h (by omega) hK hr f g hd hu hcl.2.2.2
  let t := Real.log (D.submatrix f g).permanent-Real.log D.permanent
  have hsmall : |t|≤1 := he.trans ((div_le_one hK0).mpr hE0)
  refine ⟨Real.exp t-1,(Real.abs_exp_sub_one_le hsmall).trans (by
    change 2*|t|≤2*E/K
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num)),?_⟩
  rw [show 1+(Real.exp t-1)=Real.exp t by ring]
  exact recupera_cociente_mascara hK _ f g (by exact_mod_cast hl) (permanente_biestocastico_pos hd) hp

/-- Lema 6.1 a partir de (L*) por comparación de los dos permanentes, de los escalados y
de sus determinantes. -/
theorem hipCasillas_de_hipLestrella (hL : HipLestrella) : HipCasillas := by
  intro M₀ γ hM hγ hg
  obtain ⟨N,C,h⟩ := cociente_regular_de_estatica hL hM hγ hg
  refine ⟨max N 2,C,?_⟩
  intro n ℓ hn M inst hr hc hsize hgap
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      let cl : MascaraRegularClase M ℓ M₀ γ := ⟨hr,hc,hsize,hgap⟩
      have hN : N≤k+2 := by omega
      have hl {i j : Fin (k+2)} (hij : M i j) : 0<ℓ := by
        rw [← hr i]; exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩⟩
      constructor
      · intro i j hij
        have hh := h (r:=1) hN rfl (by norm_num) (hl hij) M cl i.succAboveEmb j.succAboveEmb
        rw [prob_casilla_eq_cociente hij]
        simpa only [pow_one] using hh
      · intro i j i' j' hij hij' hi hj
        rcases i.eq_self_or_eq_succAbove i' with he | ⟨x,hx⟩
        · exact (hi he.symm).elim
        rcases j.eq_self_or_eq_succAbove j' with he | ⟨y,hy⟩
        · exact (hj he.symm).elim
        subst i'
        subst j'
        rw [prob_dos_casillas_eq_cociente hij hij']
        exact h (r:=2) hN rfl (by norm_num) (hl hij) M cl
          (x.succAboveEmb.trans i.succAboveEmb) (y.succAboveEmb.trans j.succAboveEmb)

end Erdos725.Articulo1

