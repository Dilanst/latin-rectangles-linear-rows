import Erdos725Articulo1.ProductoWick
import Erdos725Articulo1.SerieWick

open Finset Matrix PowerSeries

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem empaqueta {T : Type*} [AddCommMonoid T] (d : ℕ) (f : (ι → ℕ) → T) :
    (∑ g ∈ finsuppAntidiag (univ : Finset ι) d, f g) =
      ∑ g : ι → Fin (d+1), if ∑ i, (g i).val = d then f (fun i => (g i).val) else 0 := by
  classical
  symm
  rw [← sum_filter]
  apply sum_bij (fun g _ => Finsupp.equivFunOnFinite.symm (fun i => (g i).val))
  · intro g hg
    exact mem_finsuppAntidiag.mpr ⟨by simpa using (mem_filter.mp hg).2,subset_univ _⟩
  · intro g _ k _ he
    funext i
    exact Fin.ext (congrArg (fun w : ι →₀ ℕ => w i) he)
  · intro g hg
    have hsum := (mem_finsuppAntidiag.mp hg).1
    let k (i : ι) : Fin (d+1) := ⟨g i, Nat.lt_succ_of_le
      ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum)⟩
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hsum⟩,by ext; rfl⟩
  · intro g _
    rfl

private def ocurrencias (d : ι → ℕ) (l : List ι) : List ι :=
  l.flatMap (fun a => List.replicate (d a) a)

omit [Fintype ι] [DecidableEq ι] in
private theorem longitud_ocurrencias (d : ι → ℕ) (l : List ι) :
    (ocurrencias d l).length = (l.map d).sum := by
  induction l with
  | nil => simp [ocurrencias]
  | cons i l ih => simp [ocurrencias]

omit [Fintype ι] [DecidableEq ι] in
private theorem monomio_ocurrencias (d : ι → ℕ) (l : List ι) :
    monomioLista (ocurrencias d l) = (l.map (fun i => (MvPolynomial.X i : Pol ι)^d i)).prod := by
  induction l with
  | nil => simp [ocurrencias,monomioLista]
  | cons i l ih =>
    simpa [ocurrencias,monomioLista] using ih

/-- La componente de grado 2p del producto de vértices genera exactamente la clase de p pares. -/
theorem momento_producto (A : Matrix ι ι ℝ) (L : Pol ι →ₗ[ℝ] ℝ)
    (h : ∀ a P, L (MvPolynomial.X a * P) = L (derivaFila A a P)) (p : ℕ) :
    inclina L potencial (coeff (2*p) productoVertice) = inclina L potencial 1 *
      terminosPares (univ : Finset ι).toList (matrizInclinada A) p := by
  classical
  let M := inclina L (potencial (ι:=ι))
  let l := (univ : Finset ι).toList
  rw [productoVertice,coeff_prod,map_sum]
  simp_rw [coef_factorFormal]
  rw [empaqueta (ι:=ι) (2*p) (fun d => M (∏ i, (MvPolynomial.X i)^d i *
    algebraMap ℚ (Pol ι) (phi (d i))))]
  rw [terminosPares,mul_sum]
  apply sum_congr (by ext; simp)
  intro g _
  let d (i : ι) := (g i).val
  let w := ∏ i, phi (d i)
  have hlen : (ocurrencias d l).length = ∑ i, d i := by
    rw [longitud_ocurrencias,Finset.sum_map_toList]
  change (if ∑ i, d i = 2*p then M (∏ i, (MvPolynomial.X i)^d i *
    algebraMap ℚ (Pol ι) (phi (d i))) else 0) =
      M 1 * (if (ocurrencias d l).length = 2*p then algebraMap ℚ Serie ((l.map (fun a => phi (d a))).prod) *
        wick (matrizInclinada A) p (ocurrencias d l) else 0)
  rw [hlen]
  split_ifs with hd
  · have hm : (l.map (fun i => phi (d i))).prod = w := Finset.prod_map_toList _ _
    have hv : (∏ i, (MvPolynomial.X i : Pol ι)^d i) = monomioLista (ocurrencias d l) := by
      rw [monomio_ocurrencias,Finset.prod_map_toList]
    rw [prod_mul_distrib, ← map_prod,hm,hv]
    have he : algebraMap ℚ (Pol ι) w = MvPolynomial.C (w : ℝ) :=
      IsScalarTower.algebraMap_apply ℚ ℝ (Pol ι) w
    have he' : algebraMap ℚ Serie w = C (w : ℝ) := IsScalarTower.algebraMap_apply ℚ ℝ Serie w
    rw [he,he',mul_comm (monomioLista _),← MvPolynomial.smul_eq_C_mul,map_smul,
      PowerSeries.smul_eq_C_mul]
    change C (w : ℝ) * inclina L potencial (monomioLista _) = _
    rw [wick_inclinado A L h p _ (hlen.trans hd)]
    ring
  · rw [mul_zero]

end Erdos725.Articulo1.Diagramas
