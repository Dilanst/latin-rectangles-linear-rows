import Erdos725Articulo1.ExcesoConcreto
import Erdos725Articulo1.TruncacionClases

open PowerSeries Finset

namespace Erdos725.Articulo1.Diagramas

/-- Evaluación en uno con convergencia absoluta de los coeficientes. -/
def Evalua (f : PowerSeries ℝ) (x : ℝ) : Prop :=
  Summable (fun n => |coeff n f|) ∧ HasSum (fun n => coeff n f) x

private theorem peso_en_uno (f : PowerSeries ℝ) : pesoCoef 1 f = fun n => |coeff n f| := by
  funext n; simp [pesoCoef]

theorem evalua_constante (x : ℝ) : Evalua (C x) x := by
  refine ⟨by simpa only [peso_en_uno] using (mayorada_c 1 x).1,?_⟩
  simpa [coeff_C] using hasSum_ite_eq (0:ℕ) x

theorem Evalua.suma {f g : PowerSeries ℝ} {x y : ℝ} (hf : Evalua f x) (hg : Evalua g y) :
    Evalua (f+g) (x+y) := by
  constructor
  · exact (hf.1.add hg.1).of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => by
      rw [map_add]; exact abs_add_le ..)
  · simpa only [map_add] using hf.2.add hg.2

private theorem cauchy_valores (f g : ℕ → ℝ) (hf : Summable (fun n => |f n|))
    (hg : Summable (fun n => |g n|)) :
    (∑' n : ℕ, ∑ ij ∈ antidiagonal n, f ij.1*g ij.2) = (∑' n, f n)*(∑' n, g n) := by
  have ha : Summable (fun q : ℕ×ℕ => f q.1*g q.2) :=
    summable_mul_of_summable_norm (f:=f) (g:=g) hf hg
  exact (hf.of_abs.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_abs ha).symm

theorem Evalua.producto {f g : PowerSeries ℝ} {x y : ℝ} (hf : Evalua f x) (hg : Evalua g y) :
    Evalua (f*g) (x*y) := by
  have hF : Mayorada 1 f (∑' n, pesoCoef 1 f n) := ⟨by simpa only [peso_en_uno] using hf.1,le_refl _⟩
  have hG : Mayorada 1 g (∑' n, pesoCoef 1 g n) := ⟨by simpa only [peso_en_uno] using hg.1,le_refl _⟩
  have hs : Summable (fun n => |coeff n (f*g)|) := by
    simpa only [peso_en_uno] using (hF.producto (by norm_num) hG).1
  have hh : (∑' n : ℕ, coeff n (f*g))=x*y := by
    rw [← hf.2.tsum_eq, ← hg.2.tsum_eq]
    simpa only [coeff_mul] using
      cauchy_valores (fun n => coeff n f) (fun n => coeff n g) hf.1 hg.1
  have hsum : Summable (fun n => coeff n (f*g)) := hs.of_abs
  exact ⟨hs,hh ▸ hsum.hasSum⟩

private theorem evalua_lista {α : Type*} (l : List α) (f : α→PowerSeries ℝ) (g : α→ℝ)
    (h : ∀a∈l, Evalua (f a) (g a)) : Evalua (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => simpa using evalua_constante 0
  | cons a l ih =>
    simpa using (h a (by simp)).suma (ih (fun t ht => h t (List.mem_cons_of_mem a ht)))

theorem evalua_wick {ι : Type*} (Cen : ι → ι → PowerSeries ℝ) (v : ι → ι → ℝ)
    (h : ∀ i j, Evalua (Cen i j) (v i j)) (p : ℕ) (l : List ι) :
    Evalua (wick Cen p l) (wick v p l) := by
  induction p generalizing l with
  | zero =>
    cases l with
    | nil => simpa [wick] using evalua_constante 1
    | cons a l => simpa [wick] using evalua_constante 0
  | succ p ih =>
    cases l with
    | nil => simpa [wick] using evalua_constante 0
    | cons a l =>
      exact evalua_lista (eligeOcurrencia l) _ _ (fun y _ => (h a y.1).producto (ih y.2))

theorem evalua_suma {α : Type*} (s : Finset α) (f : α → PowerSeries ℝ) (v : α → ℝ)
    (h : ∀a∈s, Evalua (f a) (v a)) : Evalua (∑a∈s, f a) (∑a∈s, v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalua_constante 0
  | insert a s ha ih =>
    simpa [ha] using (h a (by simp)).suma (ih (fun b hb => h b (mem_insert_of_mem hb)))

private theorem evalua_racional (q : ℚ) :
    Evalua (algebraMap ℚ (PowerSeries ℝ) q) (algebraMap ℚ ℝ q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℝ (PowerSeries ℝ)]
  exact evalua_constante _

theorem evalua_clase_uno {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cen : ι → ι → PowerSeries ℝ) (v : ι → ι → ℝ) (h : ∀ i j, Evalua (Cen i j) (v i j)) :
    Evalua (claseUno Cen) (claseUno v) := by
  unfold claseUno
  apply Evalua.suma
  · exact evalua_suma _ _ _ (fun a _ => (evalua_racional _).producto (evalua_wick Cen v h _ _))
  · apply evalua_suma
    intro a _
    exact evalua_suma _ _ _ (fun b _ => (evalua_racional _).producto (evalua_wick Cen v h _ _))

theorem valor_exceso_uno {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cen : ι → ι → PowerSeries ℝ) (v : ι → ι → ℝ) (h : ∀ i j, Evalua (Cen i j) (v i j))
    (hs : ∀ i j, Cen i j=Cen j i) : valorSerie (claseExceso Cen 1) =
    (∑ a, algebraMap ℚ ℝ (-3/4) * v a a ^ 2) +
    (∑ a, ∑ b, (algebraMap ℚ ℝ (1/3) * v a b ^ 3 +
      algebraMap ℚ ℝ (1/2) * v a a * v a b * v b b)) -
    ∑ a, algebraMap ℚ ℝ (5/6) * v a a ^ 3 := by
  rw [clase_exceso_uno Cen hs,← claseUno_eq]
  exact (evalua_clase_uno Cen v h).2.tsum_eq

end Erdos725.Articulo1.Diagramas
