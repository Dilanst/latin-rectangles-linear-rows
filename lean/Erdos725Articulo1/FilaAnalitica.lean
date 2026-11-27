import Erdos725Articulo1.Entrada
import Erdos725Articulo1.Fibras

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}

noncomputable def Wfila (σ : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  let B := (Centrada σ)ᵀ * Centrada σ
  (-(Real.log (1-B).det)/2 - B.trace/2)

/-- Factorización algebraica anterior al uso de (L*) [filas.tex:16–18]. -/
theorem Yfila_eq_W_calE (hσ : EsLatino σ) (h : m < n) :
    Yfila σ = Wfila σ + calE (Normalizada σ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast h)
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hper : 0 < (matriz (Residual σ)).permanent := by
    rw [← card_emparejamientos_eq_permanent]
    exact_mod_cast card_pos.mpr (existe_emparejamiento_residual hσ h)
  have hP : 0 < (Normalizada σ).permanent := by
    rw [Normalizada, Matrix.permanent_smul]
    positivity
  have hbase : 1 - (m:ℝ)/n = ((n:ℝ)-m)/n := by field_simp
  have he : (matriz (Residual σ)).permanent / factorD m n =
      ((n:ℝ)^n * (Normalizada σ).permanent / n.factorial) / Real.exp (Razon m n/2) := by
    simp only [factorD, Razon, Normalizada, Matrix.permanent_smul, Fintype.card_fin, hbase, div_pow,
      one_pow]
    field_simp
  rw [Yfila, he, Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  unfold Wfila calE
  change _ = -(Real.log (1-(Centrada σ)ᵀ * Centrada σ).det)/2 -
    ((Centrada σ)ᵀ * Centrada σ).trace/2 + (_ + Real.log (1-(Centrada σ)ᵀ * Centrada σ).det/2)
  rw [traza_gram hσ h]
  ring

/-- Factorización de una fila con los testigos uniformes de (L*) [filas.tex:2–8]. -/
theorem factorizacion_fila (hL : HipLestrella) {M0 γ : ℝ} (hM : 1 ≤ M0)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) : ∃ n0 : ℕ, ∃ C : ℝ, ∀ n m : ℕ, n0 ≤ n → m < n →
    ∀ σ : Fin m → Equiv.Perm (Fin n), EsLatino σ → 1/(1-(m:ℝ)/n) ≤ M0 →
      ‖Centrada σ‖ ≤ 1-γ → ∃ r : ℝ,
        Yfila σ = Wfila σ + fe (Normalizada σ)/n + r ∧ |r| ≤ C/(n:ℝ)^2 := by
  obtain ⟨n0,C,hC⟩ := hL M0 γ hM hγ hγ'
  refine ⟨n0,C,?_⟩
  intro n m hsize h σ hσ hratio hnorm
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast h)
  have hentry (i j : Fin n) : Normalizada σ i j ≤ M0/n := by
    rw [normalizada_entrada]
    split
    · have he : 1/((n:ℝ)-m) = (1/(1-(m:ℝ)/n))/n := by field_simp
      exact he.trans_le (div_le_div_of_nonneg_right hratio hn.le)
    · exact div_nonneg (by linarith) hn.le
  have hh := hC n hsize (Normalizada σ) (normalizada_biestocastica hσ h) hentry hnorm
  refine ⟨_, ?_, hh⟩
  rw [Yfila_eq_W_calE hσ h]
  ring

theorem cota_eta_de_fila {Y W f f₀ r ε C CE Γ N : ℝ} (hN : 0 < N)
    (hY : Y = W + f/N + r) (hr : |r| ≤ CE/N^2) (hf : |f-f₀| ≤ C*ε)
    (hW : ε/4 ≤ W ∧ W ≤ Γ*ε/4) :
    (1/4-C/N)*ε - CE/N^2 ≤ Y-f₀/N ∧ Y-f₀/N ≤ (Γ/4+C/N)*ε + CE/N^2 := by
  rcases abs_le.mp hr with ⟨hr1,hr2⟩
  rcases abs_le.mp hf with ⟨hf1,hf2⟩
  have hl := div_le_div_of_nonneg_right hf1 hN.le
  have hu := div_le_div_of_nonneg_right hf2 hN.le
  rw [hY]
  rcases hW with ⟨hw1,hw2⟩
  ring_nf at hl hu hw1 hw2 hr1 hr2 ⊢
  constructor <;> linarith

/-- Las dos cotas escalares del logaritmo que se suman sobre el espectro [filas.tex:18–20]. -/
theorem cotas_log_uno_menos {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    x^2/2 ≤ -Real.log (1-x)-x ∧ -Real.log (1-x)-x ≤ x^2/(2*(1-x)) := by
  let f (u : ℝ) := -Real.log (1-u)-u-u^2/2
  let g (u : ℝ) := u^2/(2*(1-u))+Real.log (1-u)+u
  have hlog (u : ℝ) (hu : u < 1) :
      HasDerivAt (fun t : ℝ => Real.log (1-t)) (-1/(1-u)) u := by
    convert (((hasDerivAt_id u).const_sub 1).log (by dsimp; linarith)) using 1
  have hf (u : ℝ) (hu : u < 1) : HasDerivAt f (u^2/(1-u)) u := by
    have hh := (((hlog u hu).neg.sub (hasDerivAt_id u)).sub (((hasDerivAt_id u).pow 2).div_const 2))
    convert hh using 1
    dsimp
    field_simp [ne_of_gt (sub_pos.mpr hu)]
    ring
  have hg (u : ℝ) (hu : u < 1) : HasDerivAt g (u^2/(2*(1-u)^2)) u := by
    have hh := (((((hasDerivAt_id u).pow 2).div (((hasDerivAt_id u).const_sub 1).const_mul 2)
      (by dsimp; linarith)).add (hlog u hu)).add (hasDerivAt_id u))
    convert hh using 1
    dsimp
    field_simp [ne_of_gt (sub_pos.mpr hu)]
    ring
  have mono (p p' : ℝ → ℝ) (hp : ∀ u, u < 1 → HasDerivAt p (p' u) u)
      (hd : ∀ u, u < 1 → 0 ≤ p' u) : p 0 ≤ p x := by
    let D := Set.Iio (1 : ℝ)
    have hd' : ∀ u ∈ D, HasDerivAt p (p' u) u := fun u hu => hp u hu
    have hm := monotoneOn_of_deriv_nonneg (convex_Iio (1:ℝ))
      (fun u hu => (hd' u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd' u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : u ∈ D := interior_subset hu
        rw [(hd' u hu').deriv]
        exact hd u hu')
    exact hm (by norm_num) hx' hx
  have h1 := mono f _ hf (fun u hu => div_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.le))
  have h2 := mono g _ hg (fun u _ => div_nonneg (sq_nonneg _) (by positivity))
  simp [f] at h1
  simp [g] at h2
  constructor <;> linarith

end Erdos725.Articulo1
