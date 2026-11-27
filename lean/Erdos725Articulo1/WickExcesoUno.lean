import Erdos725Articulo1.Enunciados

open Finset

namespace Erdos725.Articulo1.Diagramas

/-- F(X)=(1+X) exp(-X) exp(X²/2), como serie formal de coeficientes racionales. -/
noncomputable def serieVertice : PowerSeries ℚ :=
  (1 + PowerSeries.X) *
    (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) *
    PowerSeries.expand 2 (by decide) (PowerSeries.rescale (1/2 : ℚ) (PowerSeries.exp ℚ)))

noncomputable def phi (g : ℕ) : ℚ := PowerSeries.coeff g serieVertice

theorem primeros_phi : phi 0 = 1 ∧ phi 1 = 0 ∧ phi 2 = 0 ∧ phi 3 = 1/3 ∧ phi 4 = -1/4 := by
  unfold phi serieVertice
  simp only [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ, PowerSeries.coeff_rescale, PowerSeries.coeff_expand,
    PowerSeries.coeff_X, PowerSeries.coeff_one, Nat.factorial]

/-- Elegir una ocurrencia conserva su multiplicidad, también cuando varias etiquetas coinciden. -/
def eligeOcurrencia {ι : Type*} : List ι → List (ι × List ι)
  | [] => []
  | a :: as => (a, as) :: (eligeOcurrencia as).map (fun y => (y.1, a :: y.2))

/-- Suma de Wick con p pares. Se empareja la primera ocurrencia con cada pareja posible. -/
def wick {ι R : Type*} [CommRing R] (C : ι → ι → R) : ℕ → List ι → R
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 0
  | p + 1, a :: as =>
    ((eligeOcurrencia as).map (fun y => C a y.1 * wick C p y.2)).sum

theorem wick_cuatro {ι R : Type*} [CommRing R] (C : ι → ι → R) (a : ι) :
    wick C 2 [a,a,a,a] = 3 * C a a ^ 2 := by
  simp [wick, eligeOcurrencia]
  ring

theorem wick_tres_tres {ι R : Type*} [CommRing R] (C : ι → ι → R) (a b : ι) :
    wick C 3 [a,a,a,b,b,b] = 6 * C a b ^ 3 + 9 * C a a * C a b * C b b := by
  simp [wick, eligeOcurrencia]
  ring

/-- Tras omitir los términos constantes, ninguna otra lista de grados da exceso uno. -/
theorem grados_exceso_uno (g : List ℕ) (hg : ∀ d ∈ g, 3 ≤ d)
    (hs : (g.map (fun d => d-2)).sum = 2) : g = [4] ∨ g = [3,3] := by
  have hlen (l : List ℕ) (h : ∀ d ∈ l, 3 ≤ d) :
      l.length ≤ (l.map (fun d => d-2)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h := hlen g hg
  rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c,t⟩⟩⟩
  · simp at hs
  · have ha := hg a (by simp)
    simp at hs
    left
    congr 1
    omega
  · have ha := hg a (by simp)
    have hb := hg b (by simp)
    simp at hs
    right
    have ha' : a = 3 := by omega
    have hb' : b = 3 := by omega
    simp [ha', hb']
  · simp only [List.length_cons] at h
    omega

section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

/-- El factor 1/2 cuenta una vez cada par de vértices distintos en la suma ordenada. -/
noncomputable def claseUno (C : ι → ι → R) : R :=
  (∑ a, algebraMap ℚ R (phi 4) * wick C 2 [a,a,a,a]) +
  ∑ a, ∑ b ∈ univ.erase a,
    algebraMap ℚ R (phi 3 ^ 2 / 2) * wick C 3 [a,a,a,b,b,b]

private theorem factor (q n : ℚ) (x : R) :
    algebraMap ℚ R q * (algebraMap ℚ R n * x) = algebraMap ℚ R (q*n) * x := by
  rw [map_mul, mul_assoc]

/-- Fórmula de exceso uno con la corrección diagonal [ap_estatica.tex:15–19].
Admite como covarianza una matriz de series formales. -/
theorem claseUno_eq (C : ι → ι → R) : claseUno C =
    (∑ a, algebraMap ℚ R (-3/4) * C a a ^ 2) +
    (∑ a, ∑ b, (algebraMap ℚ R (1/3) * C a b ^ 3 +
      algebraMap ℚ R (1/2) * C a a * C a b * C b b)) -
    ∑ a, algebraMap ℚ R (5/6) * C a a ^ 3 := by
  let u (a b : ι) := algebraMap ℚ R (1/3) * C a b ^ 3 +
    algebraMap ℚ R (1/2) * C a a * C a b * C b b
  have h4 (a : ι) : algebraMap ℚ R (phi 4) * wick C 2 [a,a,a,a] =
      algebraMap ℚ R (-3/4) * C a a ^ 2 := by
    rw [wick_cuatro, primeros_phi.2.2.2.2, ← map_ofNat (algebraMap ℚ R) 3, factor]
    norm_num
  have h3 (a b : ι) : algebraMap ℚ R (phi 3 ^ 2 / 2) * wick C 3 [a,a,a,b,b,b] = u a b := by
    rw [wick_tres_tres, primeros_phi.2.2.2.1, mul_add]
    unfold u
    simp only [mul_assoc]
    rw [← map_ofNat (algebraMap ℚ R) 6, ← map_ofNat (algebraMap ℚ R) 9, factor, factor]
    norm_num
  have hdiag (a : ι) : u a a = algebraMap ℚ R (5/6) * C a a ^ 3 := by
    unfold u
    rw [show algebraMap ℚ R (1/2) * C a a * C a a * C a a =
      algebraMap ℚ R (1/2) * C a a ^ 3 by ring, ← add_mul, ← map_add]
    norm_num
  have he (a : ι) : (∑ b ∈ univ.erase a, u a b) =
      (∑ b, u a b) - algebraMap ℚ R (5/6) * C a a ^ 3 := by
    rw [← hdiag, eq_sub_iff_add_eq]
    exact sum_erase_add _ _ (mem_univ _)
  simp only [claseUno, h3, h4, he, sum_sub_distrib]
  unfold u
  abel

end

end Erdos725.Articulo1.Diagramas
