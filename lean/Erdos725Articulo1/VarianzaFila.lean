import Erdos725Articulo1.Fibras
import Erdos725Articulo1.VarianzaLi

open Finset

namespace Erdos725.Articulo1
namespace VarianzaFila

variable {m n : ℕ}

def chi (R : Fin m → Equiv.Perm (Fin n)) (r : Fin m) (i j : Fin n) : ℝ :=
  if R r i ∈ Simbolos R j then 1 else 0

theorem suma_chi {R : Fin m → Equiv.Perm (Fin n)} (hR : EsLatino R) (i j : Fin n) :
    ∑ r, chi R r i j = (Codigo R i j : ℝ) := by
  have he : (∑ v ∈ Simbolos R i, if v ∈ Simbolos R j then (1 : ℝ) else 0) =
      ∑ r, chi R r i j := sum_image (fun r _ q _ h => colLi_inyectiva hR i h)
  rw [← he]
  unfold Codigo
  have hh : Simbolos R i ∩ Simbolos R j = (Simbolos R i).filter (· ∈ Simbolos R j) := by ext; simp
  rw [hh, card_filter]; push_cast; rfl

theorem simbolos_borrar {T : Fin (m+1) → Equiv.Perm (Fin n)} (hT : EsLatino T)
    (r : Fin (m+1)) (i : Fin n) : Simbolos (r.removeNth T) i = (Simbolos T i).erase (T r i) := by
  ext v
  rw [mem_erase, simbolos_iff_rango, simbolos_iff_rango]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨hT _ _ (Fin.succAbove_ne r q) i, r.succAbove q, rfl⟩
  · rintro ⟨hn, q, rfl⟩
    rcases r.eq_self_or_eq_succAbove q with he | ⟨a, ha⟩
    · exact (hn (he ▸ rfl)).elim
    · exact ⟨a, ha ▸ rfl⟩

theorem chi_diferencia {T : Fin (m+1) → Equiv.Perm (Fin n)} (hT : EsLatino T)
    (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j) :
    chi T r i j =
      if T r i ∈ Simbolos (r.removeNth T) j \ Simbolos (r.removeNth T) i then 1 else 0 := by
  rw [simbolos_borrar hT, simbolos_borrar hT]
  simp [chi, (T r).injective.ne hij]

theorem diferencia_codigo {T : Fin (m+1) → Equiv.Perm (Fin n)} (hT : EsLatino T)
    (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j) :
    (Codigo T i j : ℝ) - Codigo (r.removeNth T) i j = chi T r i j + chi T r j i := by
  let A := Simbolos T i
  let C := Simbolos T j
  let x := T r i
  let y := T r j
  have hxy : x ≠ y := (T r).injective.ne hij
  have hx : x ∈ A := mem_image.mpr ⟨r, mem_univ _, rfl⟩
  have hy : y ∈ C := mem_image.mpr ⟨r, mem_univ _, rfl⟩
  have hset : A.erase x ∩ C.erase y = ((A ∩ C).erase x).erase y := by
    ext z; simp; tauto
  unfold Codigo
  rw [simbolos_borrar hT, simbolos_borrar hT]
  change ((A ∩ C).card : ℝ) - (A.erase x ∩ C.erase y).card =
    (if x ∈ C then 1 else 0) + (if y ∈ A then 1 else 0)
  rw [hset]
  have her (S : Finset (Fin n)) (v : Fin n) : ((S.erase v).card : ℝ) =
      (S.card : ℝ) - (if v ∈ S then 1 else 0) := by
    by_cases he : v ∈ S
    · have hn : 0 < S.card := card_pos.mpr ⟨v, he⟩
      simp [he, card_erase_of_mem, Nat.cast_sub (show 1 ≤ S.card by omega)]
    · simp [he]
  rw [her, her]
  simp only [mem_erase, mem_inter, hx, hy, true_and, and_true]
  simp only [and_iff_right (Ne.symm hxy)]
  ring

theorem suma_c {T : Fin m → Equiv.Perm (Fin n)} (hT : EsLatino T) (i j : Fin n) :
    (∑ r, (chi T r i j + chi T r j i)) = 2 * (Codigo T i j : ℝ) := by
  rw [sum_add_distrib, suma_chi hT, suma_chi hT]
  simp [Codigo, inter_comm (Simbolos T j), two_mul]

section Fibras
variable {S I : Type*} [Fintype S] [DecidableEq I] (u : S → I)

def fibra (x : S) : Finset S := univ.filter (fun y => u y = u x)

noncomputable def prom (f : S → ℝ) (x : S) : ℝ :=
  (∑ y ∈ fibra u x, f y) / (fibra u x).card

theorem fibra_eq {x y : S} (h : u x = u y) : fibra u x = fibra u y := by simp only [fibra,h]

theorem fibra_positiva (x : S) : 0 < (fibra u x).card := card_pos.mpr ⟨x, by simp [fibra]⟩

theorem prom_constante (a : ℝ) (x : S) : prom u (fun _ => a) x = a := by
  have hp : ((fibra u x).card : ℝ) ≠ 0 := by exact_mod_cast (fibra_positiva u x).ne'
  simp [prom, hp]

theorem prom_adjunto (f g : S → ℝ) : ∑ x, f x * prom u g x = ∑ x, prom u f x * g x := by
  classical
  have he (v : S → ℝ) (x : S) : prom u v x = ∑ y, if u y = u x then v y / (fibra u x).card else 0 := by
    simp [prom, ← sum_filter, fibra, sum_div]
  simp_rw [he, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : u x = u y
  · rw [if_pos h, if_pos h.symm, fibra_eq u h]
    ring
  · simp [h, Ne.symm h]

theorem prom_sobre_fibra (f : S → ℝ) (h : ∀ x y, u x = u y → f x = f y) (x : S) :
    prom u f x = f x := by
  rw [← prom_constante u (f x) x]
  unfold prom
  congr 1
  exact sum_congr rfl (fun y hy => h y x (mem_filter.mp hy).2)

theorem prom_idem (f : S → ℝ) (x : S) : prom u (prom u f) x = prom u f x :=
  prom_sobre_fibra u _ (fun x y h => by simp only [prom, fibra_eq u h]) x

/-- Identidad de varianza para dos extracciones independientes de la misma fibra. -/
theorem covarianza_fibra (Z c : S → ℝ) (μ : ℝ)
    (h : ∀ x y, u x = u y → Z x - c x = Z y - c y) :
    (∑ x, (Z x - μ) * (c x - prom u c x)) =
    ∑ x, ((c x)^2 - (prom u c x)^2) := by
  let f (x) := Z x - c x - μ
  have hf (x) : prom u f x = f x := prom_sobre_fibra u f (fun x y e => by simp only [f,h x y e]) x
  have h1 := prom_adjunto u f c
  simp_rw [hf] at h1
  have h2 := prom_adjunto u (prom u c) c
  simp_rw [prom_idem] at h2
  have hx (x) : (Z x - μ) * (c x - prom u c x) =
      (f x*c x - f x*prom u c x) + ((c x)^2 - prom u c x * c x) := by unfold f; ring
  simp only [hx, sum_add_distrib, sum_sub_distrib, h1, sub_self, zero_add]
  simp only [sq] at h2 ⊢
  linarith only [h2]

end Fibras

abbrev Rect (m n : ℕ) := ↥(Lat m n)

def borrar (r : Fin (m+1)) (R : Rect (m+1) n) := r.removeNth R.val

noncomputable def alfa (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :=
  prom (borrar r) (fun S => chi S.val r i j) R

noncomputable def conjunta (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :=
  prom (borrar r) (fun S => chi S.val r i j * chi S.val r j i) R

noncomputable def kappa (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :=
  conjunta R r i j - alfa R r i j * alfa R r j i

def ancho (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) : ℝ :=
  m - (Codigo (borrar r R) i j : ℝ)

noncomputable def theta (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :=
  ((n : ℝ)-m) * (alfa R r i j + alfa R r j i) - 2*ancho R r i j

noncomputable def xi (R : Rect (m+1) n) (i j : Fin n) :=
  -(∑ r, theta R r i j) / (((m : ℝ)+1)*((n : ℝ)-m))

noncomputable def mediaFilas (f : Rect m n → Fin m → ℝ) :=
  (∑ R, ∑ r, f R r) / ((L m n : ℝ)*m)

noncomputable def mediaRect (f : Rect m n → ℝ) := (∑ R, f R) / L m n

theorem suma_ancho (R : Rect (m+1) n) (i j : Fin n) (hij : i ≠ j) :
    ∑ r, ancho R r i j = ((m:ℝ)+1)*m - ((m:ℝ)-1)*Codigo R.val i j := by
  have hr := (mem_filter.mp R.property).2
  have he (r) : ancho R r i j = ((m:ℝ) - Codigo R.val i j) + (chi R.val r i j + chi R.val r j i) := by
    unfold ancho borrar
    linarith [diferencia_codigo hr r hij]
  simp_rw [he]
  rw [sum_add_distrib, suma_c hr]
  simp only [sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem regresion_fila (R : Rect (m+1) n) (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m < n) :
    (∑ r, ((chi R.val r i j + chi R.val r j i) - (alfa R r i j + alfa R r j i))) =
    ((m:ℝ)+1) * ((2*((n:ℝ)-1)/(((m:ℝ)+1)*((n:ℝ)-m))) *
      ((Codigo R.val i j : ℝ) - ((m:ℝ)+1)*m/((n:ℝ)-1)) + xi R i j) := by
  have h1 : (0 : ℝ) < (n : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have h2 : (0 : ℝ) < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast hmn)
  have h3 : (0 : ℝ) < (m : ℝ)+1 := by positivity
  rw [sum_sub_distrib, suma_c (mem_filter.mp R.property).2]
  simp only [xi, theta, sum_sub_distrib, ← mul_sum, suma_ancho R i j hij]
  field_simp [h1.ne',h2.ne',h3.ne']
  ring

private theorem suma_prom {S I : Type*} [Fintype S] [DecidableEq I] (u : S → I) (f : S → ℝ) :
    ∑ x, prom u f x = ∑ x, f x := by
  simpa only [one_mul, prom_constante] using prom_adjunto u (fun _ => 1) f

private theorem var_condicional (r : Fin (m+1)) (i j : Fin n) (hij : i ≠ j) (μ : ℝ) :
    (∑ R : Rect (m+1) n, ((Codigo R.val i j : ℝ)-μ) *
      ((chi R.val r i j + chi R.val r j i) - (alfa R r i j + alfa R r j i))) =
      ∑ R : Rect (m+1) n, (alfa R r i j*(1-alfa R r i j) + alfa R r j i*(1-alfa R r j i) +
        2 * kappa R r i j) := by
  let a (x : Rect (m+1) n) := chi x.val r i j
  let b (x : Rect (m+1) n) := chi x.val r j i
  let Z (x : Rect (m+1) n) : ℝ := Codigo x.val i j
  let u := borrar (n := n) r
  have hconst (x y : Rect (m+1) n) (e : u x = u y) :
      Z x - (a x + b x) = Z y - (a y + b y) := by
    have hx := diferencia_codigo (mem_filter.mp x.property).2 r hij
    have hy := diferencia_codigo (mem_filter.mp y.property).2 r hij
    change r.removeNth x.val = r.removeNth y.val at e
    rw [e] at hx
    dsimp only [Z,a,b]
    linarith
  have hp (x : Rect (m+1) n) : prom u (fun y => a y + b y) x = alfa x r i j + alfa x r j i := by
    simp only [alfa, prom, sum_add_distrib, add_div]; rfl
  have hcov := covarianza_fibra u Z (fun y => a y + b y) μ hconst
  simp only [hp] at hcov
  rw [show (∑ R : Rect (m+1) n, ((Codigo R.val i j : ℝ)-μ) * _) = _ from hcov]
  have hsq (x : Rect (m+1) n) : (a x+b x)^2 = a x + b x + 2*(a x*b x) := by
    simp only [a,b,chi]; split_ifs <;> norm_num
  have hj := suma_prom u (fun x => a x*b x)
  have ha := suma_prom u a
  have hb := suma_prom u b
  have expand (x : Rect (m+1) n) : alfa x r i j*(1-alfa x r i j) + alfa x r j i*(1-alfa x r j i) +
      2 * kappa x r i j = (alfa x r i j + alfa x r j i + 2 * conjunta x r i j) -
      (alfa x r i j + alfa x r j i)^2 := by unfold kappa; ring
  simp only [hsq, expand, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  change (∑ x, conjunta x r i j) = _ at hj
  change (∑ x, alfa x r i j) = _ at ha
  change (∑ x, alfa x r j i) = _ at hb
  rw [ha,hb,hj]

noncomputable def lambda (m n : ℕ) : ℝ := 2*((n:ℝ)-1)/(((m:ℝ)+1)*((n:ℝ)-m))
noncomputable def centro (m n : ℕ) : ℝ := ((m:ℝ)+1)*m/((n:ℝ)-1)

/-- Identidad B1 tras eliminar el incremento por simetría en cada fibra [varianza.tex:37–45]. -/
theorem identidad_B1 (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m+1 ≤ n) :
    lambda m n * mediaRect (fun R : Rect (m+1) n => ((Codigo R.val i j : ℝ)-centro m n)^2) =
    mediaFilas (fun R : Rect (m+1) n => fun r =>
      alfa R r i j*(1-alfa R r i j) + alfa R r j i*(1-alfa R r j i) + 2*kappa R r i j) -
    mediaRect (fun R : Rect (m+1) n => ((Codigo R.val i j : ℝ)-centro m n)*xi R i j) := by
  let Z (R : Rect (m+1) n) : ℝ := Codigo R.val i j - centro m n
  let V (R : Rect (m+1) n) (r : Fin (m+1)) := alfa R r i j*(1-alfa R r i j) +
    alfa R r j i*(1-alfa R r j i) + 2*kappa R r i j
  have he : ∑ R, ∑ r, V R r =
      ∑ R, Z R * (((m:ℝ)+1)*(lambda m n*Z R + xi R i j)) := by
    rw [sum_comm]
    simp only [V]
    simp_rw [← var_condicional _ i j hij (centro m n)]
    rw [sum_comm]
    apply sum_congr rfl
    intro R _
    rw [← mul_sum, regresion_fila R i j hij hm (by omega)]
    rfl
  have hs (R) : Z R * (((m:ℝ)+1)*(lambda m n*Z R + xi R i j)) =
      ((m:ℝ)+1)*(lambda m n*(Z R)^2 + Z R * xi R i j) := by ring
  simp only [hs, ← mul_sum, sum_add_distrib] at he
  change lambda m n * ((∑ R, (Z R)^2) / L (m+1) n) =
    (∑ R, ∑ r, V R r)/((L (m+1) n : ℝ)*(m+1:ℕ)) - (∑ R, Z R*xi R i j)/L (m+1) n
  have hL : (0:ℝ) < L (m+1) n := by exact_mod_cast L_pos _ _ hmn
  have hM : (0:ℝ) < (m:ℝ)+1 := by positivity
  rw [he, Nat.cast_succ]
  field_simp
  ring

end VarianzaFila
end Erdos725.Articulo1
