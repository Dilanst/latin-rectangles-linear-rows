import Erdos725Articulo1.VarianzaFila
import Erdos725Articulo1.SucesoBueno

open Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.VarianzaFila

variable {m n : ℕ}

def libres (S : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) := Simbolos S j \ Simbolos S i

noncomputable def probMascara (S : Fin m → Equiv.Perm (Fin n)) (E : Finset (Equiv.Perm (Fin n))) : ℝ :=
  (((Emparejamientos (Residual S)).filter (· ∈ E)).card : ℝ) / (Emparejamientos (Residual S)).card

private theorem contar_rect {k : ℕ} (p : (Fin k → Equiv.Perm (Fin n)) → Prop) [DecidablePred p] :
    (univ.filter fun x : Rect k n => p x.val).card = ((Lat k n).filter p).card := by
  rw [card_filter, card_filter]
  exact Finset.sum_coe_sort (Lat k n) (fun T => if p T then (1:ℕ) else 0)

theorem prom_indicador (R : Rect (m+1) n) (r : Fin (m+1)) (E : Finset (Equiv.Perm (Fin n))) :
    prom (borrar r) (fun S => if S.val r ∈ E then 1 else 0) R = probMascara (borrar r R) E := by
  classical
  let S := borrar r R
  have hS : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  have hden : (fibra (borrar r) R).card = (FibraFila r S).card :=
    contar_rect (fun T => r.removeNth T = S)
  have hnum : ((fibra (borrar r) R).filter (fun y => y.val r ∈ E)).card =
      ((FibraFila r S).filter fun T => T r ∈ E).card := by
    simp only [fibra, FibraFila, filter_filter]
    exact contar_rect (fun T => r.removeNth T = S ∧ T r ∈ E)
  have hsum : (∑ y ∈ fibra (borrar r) R, if y.val r ∈ E then (1 : ℝ) else 0) =
      (((fibra (borrar r) R).filter (fun y => y.val r ∈ E)).card : ℝ) := by rw [card_filter]; push_cast; rfl
  unfold prom probMascara
  rw [hsum, hnum, hden, card_fibra_fila r hS, card_evento_fibra r hS E]

private theorem prom_congr {S I : Type*} [Fintype S] [DecidableEq I] (u : S → I) (x : S)
    {f g : S → ℝ} (h : ∀ y, u y = u x → f y = g y) : prom u f x = prom u g x := by
  unfold prom
  congr 1
  exact sum_congr rfl fun y hy => h y (mem_filter.mp hy).2

theorem alfa_mascara (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j) :
    alfa R r i j = probMascara (borrar r R) (univ.filter fun π => π i ∈ libres (borrar r R) i j) := by
  rw [← prom_indicador]
  apply prom_congr
  intro y he
  rw [chi_diferencia (mem_filter.mp y.property).2 r hij]
  change borrar r y = borrar r R at he
  simp only [mem_filter, mem_univ, true_and, libres]
  change (if _ ∈ libres (borrar r y) i j then _ else _) = _
  rw [he]
  rfl

theorem conjunta_mascara (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j) :
    conjunta R r i j = probMascara (borrar r R) (univ.filter fun π =>
      π i ∈ libres (borrar r R) i j ∧ π j ∈ libres (borrar r R) j i) := by
  rw [← prom_indicador]
  apply prom_congr
  intro y he
  rw [chi_diferencia (mem_filter.mp y.property).2 r hij,
    chi_diferencia (mem_filter.mp y.property).2 r hij.symm]
  change (if _ ∈ libres (borrar r y) i j then _ else _) *
    (if _ ∈ libres (borrar r y) j i then _ else _) = _
  rw [he]
  simp only [mem_filter, mem_univ, true_and]
  split_ifs <;> simp_all

theorem masa_un_sitio (S : Fin m → Equiv.Perm (Fin n)) (A : Finset (Fin n)) (i : Fin n) :
    probMascara S (univ.filter fun π => π i ∈ A) =
      ∑ v ∈ A, ((((Emparejamientos (Residual S)).filter fun π => π i = v).card : ℝ) /
        (Emparejamientos (Residual S)).card) := by
  classical
  unfold probMascara
  simp only [mem_filter, mem_univ, true_and]
  rw [← sum_div]
  congr 1
  exact_mod_cast (sum_card_fiberwise_eq_card_filter (Emparejamientos (Residual S)) A (fun π => π i)).symm

theorem masa_dos_sitios (S : Fin m → Equiv.Perm (Fin n)) (A D : Finset (Fin n)) (i j : Fin n) :
    probMascara S (univ.filter fun π => π i ∈ A ∧ π j ∈ D) =
      ∑ v ∈ A, ∑ w ∈ D, ((((Emparejamientos (Residual S)).filter
        fun π => π i = v ∧ π j = w).card : ℝ) / (Emparejamientos (Residual S)).card) := by
  classical
  unfold probMascara
  simp only [mem_filter, mem_univ, true_and]
  simp_rw [← sum_div]
  congr 1
  have hh := sum_card_fiberwise_eq_card_filter (Emparejamientos (Residual S)) (A ×ˢ D)
    (fun π => (π i,π j))
  rw [sum_product] at hh
  simp only [mem_product, Prod.mk.injEq] at hh
  exact_mod_cast hh.symm

theorem ancho_card (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :
    ((libres (borrar r R) i j).card : ℝ) = ancho R r i j := by
  let S := borrar r R
  have hS : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  have hh := card_sdiff_add_card_inter (Simbolos S j) (Simbolos S i)
  rw [inter_comm, card_simbolos hS] at hh
  change (libres S i j).card + Codigo S i j = m at hh
  have he : ((libres S i j).card : ℝ) + Codigo S i j = m := by exact_mod_cast hh
  exact eq_sub_of_add_eq he

noncomputable def una (S : Fin m → Equiv.Perm (Fin n)) (i v : Fin n) : ℝ :=
  (((Emparejamientos (Residual S)).filter fun π => π i = v).card : ℝ) / (Emparejamientos (Residual S)).card

noncomputable def dos (S : Fin m → Equiv.Perm (Fin n)) (i v j w : Fin n) : ℝ :=
  (((Emparejamientos (Residual S)).filter fun π => π i = v ∧ π j = w).card : ℝ) /
    (Emparejamientos (Residual S)).card

def ControlCasillas (S : Fin m → Equiv.Perm (Fin n)) (d u : ℝ) : Prop :=
  (∀ i v, Residual S i v → |una S i v - 1/d| ≤ u/d) ∧
  (∀ i v j w, Residual S i v → Residual S j w → i ≠ j → v ≠ w → |dos S i v j w - 1/d^2| ≤ u/d^2)

private theorem sumar_error {α : Type*} (A : Finset α) (f : α → ℝ) (x e : ℝ)
    (hf : ∀ a ∈ A, |f a-x| ≤ e) : |(∑ a ∈ A, f a) - A.card*x| ≤ A.card*e := by
  have hs : ∀ u : ℝ, ∑ _ ∈ A, u = A.card*u := fun _ => by simp [nsmul_eq_mul]
  rw [← hs x, ← sum_sub_distrib, ← hs e]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum hf)

theorem rango_prob (S : Fin m → Equiv.Perm (Fin n)) (E : Finset (Equiv.Perm (Fin n))) :
    0 ≤ probMascara S E ∧ probMascara S E ≤ 1 := by
  let M := Emparejamientos (Residual S)
  change 0 ≤ ((M.filter (· ∈ E)).card : ℝ) / M.card ∧ _ ≤ _
  constructor
  · positivity
  · exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (filter_subset (· ∈ E) M)) (Nat.cast_nonneg _)

theorem rango_alfa (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j) :
    0 ≤ alfa R r i j ∧ alfa R r i j ≤ 1 := by rw [alfa_mascara R r hij]; exact rango_prob _ _

theorem rango_kappa (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j) : |kappa R r i j| ≤ 1 := by
  have ⟨a1,a2⟩ := rango_alfa R r hij
  have ⟨b1,b2⟩ := rango_alfa R r hij.symm
  have h := rango_prob (borrar r R) (univ.filter fun π =>
    π i ∈ libres (borrar r R) i j ∧ π j ∈ libres (borrar r R) j i)
  rw [← conjunta_mascara R r hij] at h
  unfold kappa
  simpa only [sub_zero] using abs_sub_le_of_le_of_le h.1 h.2 (mul_nonneg a1 b1) (mul_le_one₀ a2 b1 b2)

theorem ancho_sim (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) : ancho R r i j = ancho R r j i := by
  simp [ancho, Codigo, inter_comm]

theorem ancho_rango (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) (hm : m ≤ n) :
    0 ≤ ancho R r i j ∧ ancho R r i j ≤ (n:ℝ)-m := by
  rw [← ancho_card, ← Nat.cast_sub hm]
  refine ⟨Nat.cast_nonneg _,?_⟩
  let S := borrar r R
  have hS : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  have hsub : libres S i j ⊆ univ.filter (Residual S i) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2⟩
  exact_mod_cast (card_le_card hsub).trans_eq (residual_fila hS i)

theorem alfa_de_control (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hm : m < n) {u : ℝ} (hu : 0 ≤ u) (hh : ControlCasillas (borrar r R) ((n:ℝ)-m) u) :
    |alfa R r i j - ancho R r i j/((n:ℝ)-m)| ≤ u := by
  let S := borrar r R
  let A := libres S i j
  let d : ℝ := (n:ℝ)-m
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hm)
  have hsize : (A.card : ℝ) ≤ d := (ancho_card R r i j).trans_le (ancho_rango R r i j hm.le).2
  have he : alfa R r i j = ∑ v ∈ A, una S i v := (alfa_mascara R r hij).trans (masa_un_sitio S A i)
  have hsum := sumar_error A (una S i) (1/d) (u/d) (fun v hv =>
    hh.1 i v ((residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2))
  rw [he, ← ancho_card]
  change |(∑ v ∈ A, una S i v) - A.card/d| ≤ u
  calc
    _ ≤ A.card * (u/d) := by simpa [div_eq_mul_inv] using hsum
    _ ≤ d*(u/d) := mul_le_mul_of_nonneg_right hsize (div_nonneg hu hd.le)
    _ = _ := by field_simp

theorem conjunta_de_control (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hm : m < n) {u : ℝ} (hu : 0 ≤ u) (hh : ControlCasillas (borrar r R) ((n:ℝ)-m) u) :
    |conjunta R r i j - (ancho R r i j/((n:ℝ)-m))^2| ≤ u := by
  let S := borrar r R
  let A := libres S i j
  let D := libres S j i
  let d : ℝ := (n:ℝ)-m
  let w := ancho R r i j
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hm)
  have hw := ancho_rango R r i j hm.le
  have hcard : ((A ×ˢ D).card : ℝ) = w^2 := by
    rw [card_product, Nat.cast_mul, ancho_card R r i j, ancho_card R r j i, ancho_sim R r j i, sq]
  have he : conjunta R r i j = ∑ p ∈ A ×ˢ D, dos S i p.1 j p.2 := by
    rw [conjunta_mascara R r hij, masa_dos_sitios, sum_product]
    rfl
  have hsum := sumar_error (A ×ˢ D) (fun p => dos S i p.1 j p.2) (1/d^2) (u/d^2) (by
    intro ⟨v,w'⟩ hpair
    obtain ⟨hv,hw'⟩ := mem_product.mp hpair
    apply hh.2 i v j w' ((residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2)
      ((residual_iff_no_usado _ _).mpr (mem_sdiff.mp hw').2) hij
    intro e
    exact (mem_sdiff.mp hv).2 (e ▸ (mem_sdiff.mp hw').1))
  rw [hcard] at hsum
  rw [he]
  calc
    _ ≤ w^2 * (u/d^2) := by simpa only [div_pow, mul_one_div] using hsum
    _ ≤ d^2*(u/d^2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.1 hw.2 2) (by positivity)
    _ = _ := by field_simp

theorem kappa_de_control (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hm : m < n) {u : ℝ} (hu : 0 ≤ u) (hh : ControlCasillas (borrar r R) ((n:ℝ)-m) u) :
    |kappa R r i j| ≤ 3*u := by
  let v := ancho R r i j/((n:ℝ)-m)
  have h1 := alfa_de_control R r hij hm hu hh
  have h2 := alfa_de_control R r hij.symm hm hu hh
  rw [ancho_sim R r j i] at h2
  have hj := conjunta_de_control R r hij hm hu hh
  have hw := ancho_rango R r i j hm.le
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have hv0 : 0 ≤ v := div_nonneg hw.1 hd.le
  have hv : v ≤ 1 := (div_le_one hd).mpr hw.2
  have ha := rango_alfa R r hij
  have he : kappa R r i j = (conjunta R r i j-v^2) -
      alfa R r i j*(alfa R r j i-v) - (alfa R r i j-v)*v := by unfold kappa; ring
  rw [he]
  calc
    _ ≤ |conjunta R r i j-v^2| + |alfa R r i j*(alfa R r j i-v)| + |(alfa R r i j-v)*v| := by
      linarith [abs_sub (conjunta R r i j-v^2) (alfa R r i j*(alfa R r j i-v)),
        abs_sub ((conjunta R r i j-v^2)-alfa R r i j*(alfa R r j i-v)) ((alfa R r i j-v)*v)]
    _ ≤ u + 1*u + u*1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hv0]
      exact add_le_add (add_le_add hj (mul_le_mul ha.2 h2 (abs_nonneg _) (by norm_num)))
        (mul_le_mul h1 hv hv0 hu)
    _ = _ := by ring

end Erdos725.Articulo1.VarianzaFila
