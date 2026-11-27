import Erdos725Articulo1.SerieWick
import Erdos725Articulo1.CuentaExceso

open Finset PowerSeries

namespace Erdos725.Articulo1.Diagramas

noncomputable def pesoCoef (r : ℝ) (f : PowerSeries ℝ) (n : ℕ) := r^n*|coeff n f|

def Mayorada (r : ℝ) (f : PowerSeries ℝ) (A : ℝ) : Prop :=
  Summable (pesoCoef r f) ∧ (∑' n, pesoCoef r f n) ≤ A

private theorem peso_pos {r : ℝ} (hr : 0≤r) (f : PowerSeries ℝ) (n : ℕ) :
    0≤pesoCoef r f n := mul_nonneg (pow_nonneg hr _) (abs_nonneg _)

theorem Mayorada.mono {r A B : ℝ} {f : PowerSeries ℝ} (h : Mayorada r f A) (hAB : A≤B) :
    Mayorada r f B := ⟨h.1,h.2.trans hAB⟩

theorem mayorada_c (r a : ℝ) : Mayorada r (C a) |a| := by
  have h : pesoCoef r (C a) = fun n => if n=0 then |a| else 0 := by
    funext n; cases n <;> simp [pesoCoef]
  refine ⟨(summable_nat_add_iff 1).mp ?_,?_⟩
  · simpa [h] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  · simp [h]

theorem Mayorada.suma {r A B : ℝ} {f g : PowerSeries ℝ} (hr : 0≤r)
    (h : Mayorada r f A) (k : Mayorada r g B) : Mayorada r (f+g) (A+B) := by
  have hh n : pesoCoef r (f+g) n ≤ pesoCoef r f n + pesoCoef r g n := by
    simp only [pesoCoef,map_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le ..) (pow_nonneg hr _)
  have hs := h.1.add k.1
  have hfg := hs.of_nonneg_of_le (peso_pos hr _) hh
  refine ⟨hfg,(hfg.tsum_le_tsum hh hs).trans ?_⟩
  rw [h.1.tsum_add k.1]
  exact add_le_add h.2 k.2

theorem Mayorada.producto {r A B : ℝ} {f g : PowerSeries ℝ} (hr : 0≤r)
    (h : Mayorada r f A) (k : Mayorada r g B) : Mayorada r (f*g) (A*B) := by
  let F := pesoCoef r f
  let G := pesoCoef r g
  have ht := h.1.mul_of_nonneg k.1 (peso_pos hr f) (peso_pos hr g)
  have hs := summable_sum_mul_antidiagonal_of_summable_mul ht
  have hh n : pesoCoef r (f*g) n ≤ ∑ uv ∈ antidiagonal n, F uv.1*G uv.2 := by
    unfold pesoCoef
    rw [coeff_mul]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (pow_nonneg hr _)).trans_eq
    rw [mul_sum]
    apply sum_congr rfl
    intro uv huv
    rw [← mem_antidiagonal.mp huv,pow_add,abs_mul]
    dsimp [F,G,pesoCoef]; ring
  have hfg := hs.of_nonneg_of_le (peso_pos hr _) hh
  refine ⟨hfg,(hfg.tsum_le_tsum hh hs).trans ?_⟩
  rw [← h.1.tsum_mul_tsum_eq_tsum_sum_antidiagonal k.1 ht]
  exact mul_le_mul h.2 k.2 (tsum_nonneg (peso_pos hr _)) ((tsum_nonneg (peso_pos hr _)).trans h.2)

private theorem suma_lista {α : Type*} {r A : ℝ} (hr : 0≤r) (l : List α) (f : α → PowerSeries ℝ)
    (h : ∀ x∈l, Mayorada r (f x) A) : Mayorada r (l.map f).sum (l.length*A) := by
  induction l with
  | nil => simpa using mayorada_c r 0
  | cons a t ih =>
    simpa [add_mul,add_comm] using (h a (by simp)).suma hr (ih (fun x hx => h x (by simp [hx])))

private theorem ocurrencias_long {ι : Type*} (l : List ι) :
    (eligeOcurrencia l).length=l.length ∧ ∀ y∈eligeOcurrencia l, y.2.length+1=l.length := by
  induction l with
  | nil => simp [eligeOcurrencia]
  | cons a t ih =>
    refine ⟨by simp [eligeOcurrencia,ih.1],?_⟩
    intro y hy
    simp only [eligeOcurrencia,List.mem_cons,List.mem_map] at hy
    rcases hy with rfl|⟨v,hv,rfl⟩
    · rfl
    · dsimp; simp [ih.2 v hv]

/-- Suma de los valores absolutos de los coeficientes de Wick, a todos los órdenes. -/
theorem mayorada_wick {ι : Type*} {r A : ℝ} (hr : 0≤r)
    (Cen : ι → ι → PowerSeries ℝ) (hC : ∀ a b, Mayorada r (Cen a b) A)
    (p : ℕ) (l : List ι) (hne : l.length=2*p) :
    Mayorada r (wick Cen p l) ((Nat.doubleFactorial (2*p-1):ℝ)*A^p) := by
  induction p generalizing l with
  | zero =>
    have hnil : l=[] := List.length_eq_zero_iff.mp (by simpa using hne)
    subst l; simpa [wick] using mayorada_c r 1
  | succ p ih =>
    cases l with
    | nil => simp at hne
    | cons a t =>
      have hlen : t.length = 2*p+1 := by simp only [List.length_cons] at hne; omega
      have hx := suma_lista hr (eligeOcurrencia t) (fun y => Cen a y.1*wick Cen p y.2)
        (fun y hy => (hC a y.1).producto hr (ih y.2 (by have := (ocurrencias_long t).2 y hy; omega)))
      rw [(ocurrencias_long t).1,hlen] at hx
      apply hx.mono
      cases p with
      | zero => simp
      | succ p =>
        rw [show 2*(p+1+1)-1=(2*(p+1)-1)+2 by omega,Nat.doubleFactorial_add_two,pow_succ]
        rw [show 2*(p+1)-1+2=2*(p+1)+1 by omega]
        apply le_of_eq
        push_cast
        ring

end Erdos725.Articulo1.Diagramas
