import Erdos725Articulo1.PropagadorMenor
import Erdos725Articulo1.PuntoFijoMenor

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Suma sobre una contracción intermedia, medida por filas absolutas. -/
private theorem suma_abs_producto {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset ι) (x : ι → ℝ) (V : ι → κ → ℝ) {H : ℝ}
    (hV : ∀ i ∈ s, ∑ j, |V i j| ≤ H) :
    ∑ j, |∑ t ∈ s, x t*V t j| ≤ (∑ t ∈ s, |x t|)*H := by
  calc
    _ ≤ ∑ j, ∑ t ∈ s, |x t| * |V t j| := sum_le_sum fun j _ => by
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun t => x t*V t j) s
    _ = ∑ t ∈ s, |x t| * ∑ j, |V t j| := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ t ∈ s, |x t| * H := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hV t ht) (abs_nonneg _)
    _ = _ := (sum_mul ..).symm

/-- Error en un inverso aproximado al borrar índices y variar las filas conservadas.
La cota disminuye con la masa que pierde cada línea. -/
theorem defecto_inversa_menor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι ↪ κ) (L V : Matrix κ κ ℝ) (J : Matrix ι ι ℝ) (hLV : L*V=1)
    {H p q : ℝ} (hH : 0≤H) (hv : ∀ i, ∑ j, |V i j| ≤ H)
    (hp : ∀ i, ∑ j, |J i j-L (f i) (f j)| ≤ p)
    (hq : ∀ i, ∑ t ∈ (univ.map f)ᶜ, |L (f i) t| ≤ q) (i : ι) :
    ∑ j, |(1-J*V.submatrix f f) i j| ≤ (p+q)*H := by
  let S := univ.map f
  have hV (u : κ) : ∑ j, |V u (f j)| ≤ H := by
    have h := sum_le_univ_sum_of_nonneg (s := S) (fun j => abs_nonneg (V u j))
    simpa [S] using h.trans (hv u)
  have he (j : ι) : (1-J*V.submatrix f f) i j =
      (∑ t ∈ Sᶜ, L (f i) t*V t (f j)) - ∑ l, (J i l-L (f i) (f l))*V (f l) (f j) := by
    have hh := sum_add_sum_compl S (fun t => L (f i) t*V t (f j))
    have h1 : (1:Matrix κ κ ℝ) (f i) (f j) = (1:Matrix ι ι ℝ) i j := by
      simp [one_apply,f.injective.eq_iff]
    have hm : ∑ t ∈ S, L (f i) t*V t (f j) = ∑ l, L (f i) (f l)*V (f l) (f j) := by simp [S]
    rw [hm,← Matrix.mul_apply,hLV,h1] at hh
    simp only [Matrix.sub_apply,Matrix.mul_apply,submatrix_apply,sub_mul,sum_sub_distrib]
    linarith
  simp_rw [he]
  calc
    _ ≤ ∑ j, (|∑ t ∈ Sᶜ, L (f i) t*V t (f j)| + |∑ l, (J i l-L (f i) (f l))*V (f l) (f j)|) :=
      sum_le_sum fun _ _ => abs_sub _ _
    _ ≤ (∑ t ∈ Sᶜ, |L (f i) t|)*H + (∑ l, |J i l-L (f i) (f l)|)*H := by
      rw [sum_add_distrib]
      exact add_le_add (suma_abs_producto _ _ _ (fun t _ => hV t))
        (suma_abs_producto _ _ _ (fun t _ => hV (f t)))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (hp i) hH,mul_le_mul_of_nonneg_right (hq i) hH]

def signoLinea {n : ℕ} : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

noncomputable def mediaLineas (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of (fun _ _ => 1/(2*n))

noncomputable def mediaSignada (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of (fun i j => signoLinea i*signoLinea j/(2*n))

noncomputable def masaBloque {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 D Dᵀ 0

theorem simetrico_mas_media {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Propagador.simetrico D+mediaLineas n = masaBloque D+mediaSignada n := by
  ext i j
  cases i <;> cases j <;> simp [Propagador.simetrico,mediaLineas,masaBloque,mediaSignada,signoLinea,U] <;> ring

private theorem suma_simetrico {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) (i : Fin n ⊕ Fin n) : ∑ j, Propagador.simetrico D i j = 0 := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  cases i <;> simp [Fintype.sum_sum_type,Propagador.simetrico,U,sum_sub_distrib,hr,hc,hn0]

/-- Inverso de la derivada completa con la dirección de escala fijada, con su cota por fila
[ap_menores.tex:23–45]. -/
theorem inversa_margenes_completos {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (hu : ∀ i j, D i j ≤ M/n) (hg : γ≤1) (hgap : ‖D-U n‖ ≤ 1-γ) :
    ∃ T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      (1+masaBloque D+mediaSignada n)*T=1 ∧ ∀ i, ∑ j, |T i j| ≤ 3/2+7*Real.sqrt M/γ := by
  let B := Propagador.simetrico D
  let V := (1+B)⁻¹
  let P := mediaLineas n
  obtain ⟨hLV,_,_,_,hV,_⟩ := datos_inversa_propagador hn hD hM hγ hu hg hgap
  have hPB : P*B=0 := by
    ext i j
    have he (t : Fin n ⊕ Fin n) : B t j = B j t := congrArg (fun A : Matrix _ _ ℝ => A j t) (Propagador.simetria D)
    simp only [Matrix.mul_apply, P,mediaLineas,Matrix.of_apply,← mul_sum,he,
      show ∑ t, B j t=0 from suma_simetrico hn hD j,mul_zero,Matrix.zero_apply]
  have hBP : B*P=0 := by
    ext i j
    simp only [Matrix.mul_apply,P,mediaLineas,Matrix.of_apply,← sum_mul,
      show ∑ t, B i t=0 from suma_simetrico hn hD i,zero_mul,Matrix.zero_apply]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hPsum (i : Fin n ⊕ Fin n) : (∑ t, P i t)=1 := by
    simp [P,mediaLineas,Fintype.card_sum]; field_simp; ring
  have hPP : P*P=P := by
    ext i j
    change (∑ t, P i t*(1/(2*(n:ℝ)))) = _
    rw [← sum_mul,hPsum,one_mul]; rfl
  have hPV : P*V=P := calc
    _ = (P*(1+B))*V := by rw [mul_add,mul_one,hPB,add_zero]
    _ = P := by rw [Matrix.mul_assoc,show (1+B)*V=1 from hLV,mul_one]
  refine ⟨V-(1/2:ℝ) • P,?_,?_⟩
  · rw [add_assoc,← simetrico_mas_media,← add_assoc]
    change ((1+B)+P)*(V-(1/2:ℝ) • P)=1
    rw [mul_sub,Matrix.mul_smul,add_mul,show (1+B)*V=1 from hLV,hPV,add_mul,add_mul,
      one_mul,hBP,hPP,add_zero]
    module
  · intro i
    calc
      _ ≤ ∑ j, (|V i j|+(1/2:ℝ)*P i j) := sum_le_sum fun j _ => by
        rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
        apply (abs_sub _ _).trans_eq
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),
          abs_of_nonneg (by dsimp [P,mediaLineas]; positivity : 0≤P i j)]
      _ ≤ _ := by rw [sum_add_distrib,← mul_sum,hPsum,mul_one]; linarith [hV i]

noncomputable def defectoLinea {n : ℕ} (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (i : Fin n ⊕ Fin n) := ∑ j, P i j - 1

noncomputable def jacobianoMargenes {n : ℕ} (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  (1:Matrix _ _ ℝ)+Matrix.diagonal (defectoLinea P)+P+mediaSignada n

private theorem masa_retenida {k K r : ℕ} (hK : K=k+r) (g : Fin k ↪ Fin K) (x : Fin K → ℝ)
    (hx : ∀ j, 0≤x j) {M : ℝ} (hu : ∀ j, x j≤M/K) (hs : ∑ j, x j=1) :
    (∑ j, x (g j)) ≤ 1 ∧ |(∑ j, x (g j))-1| ≤ r*M/K := by
  let S := univ.map g
  have hh := sum_add_sum_compl S x
  have hcard : Sᶜ.card=r := by simp [S,card_compl,hK]
  have hm : ∑ t ∈ S, x t=∑ j, x (g j) := by simp [S]
  rw [hm,hs] at hh
  have hmiss : ∑ t ∈ Sᶜ, x t ≤ r*M/K := calc
    _ ≤ ∑ _t ∈ Sᶜ, M/K := sum_le_sum fun t _ => hu t
    _ = _ := by simp [hcard]; ring
  have hlow := sum_nonneg (s:=Sᶜ) (fun j _ => hx j)
  refine ⟨by linarith,?_⟩
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem margenes_iniciales {k K r : ℕ} (hK : K=k+r) (f g : Fin k ↪ Fin K)
    {D : Matrix (Fin K) (Fin K) ℝ} (hD : D ∈ doublyStochastic ℝ (Fin K))
    {M : ℝ} (hu : ∀ i j, D i j ≤ M/K) :
    let P := masaBloque (D.submatrix f g)
    (∀ i j, 0≤P i j) ∧ (∀ i, ∑ j, P i j ≤ 1) ∧ (∀ i, |defectoLinea P i|≤r*M/K) := by
  obtain ⟨hp,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hs (i : Fin k ⊕ Fin k) :
      (∑ j, masaBloque (D.submatrix f g) i j) ≤ 1 ∧ |defectoLinea (masaBloque (D.submatrix f g)) i|≤r*M/K := by
    cases i with
    | inl i => simpa [defectoLinea,masaBloque,Fintype.sum_sum_type] using
        masa_retenida hK g (D (f i)) (hp _) (hu _) (hr _)
    | inr j => simpa [defectoLinea,masaBloque,Fintype.sum_sum_type] using
        masa_retenida hK f (fun t => D t (g j)) (fun t => hp t _) (fun t => hu t _) (hc _)
  refine ⟨?_,fun i => (hs i).1,fun i => (hs i).2⟩
  intro i j
  cases i <;> cases j <;> first | exact hp _ _ | exact le_rfl

private theorem abs_signo {n : ℕ} (i : Fin n ⊕ Fin n) : |signoLinea i|=1 := by
  cases i <;> norm_num [signoLinea]

private theorem signo_retenido {k K : ℕ} (f g : Fin k ↪ Fin K) (i : Fin k ⊕ Fin k) :
    signoLinea (f.sumMap g i)=signoLinea i := by cases i <;> rfl

/-- Inverso aproximado de los márgenes del menor. Cada línea pierde masa a lo sumo rM/K.
La derivada por el inverso aproximado difiere de la identidad en norma de filas a lo sumo 5rMH/K. -/
theorem inversa_aproximada_margenes {k K r : ℕ} (hk : 0<k) (hK : K=k+r)
    {D : Matrix (Fin K) (Fin K) ℝ} (f g : Fin k ↪ Fin K) (hD : D ∈ doublyStochastic ℝ (Fin K))
    {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hu : ∀ i j, D i j ≤ M/K)
    (hg : γ≤1) (hgap : ‖D-U K‖ ≤ 1-γ) :
    let P := masaBloque (D.submatrix f g)
    let H := 3/2+7*Real.sqrt M/γ
    ∃ T : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ,
      (∀ i, ∑ j, |T i j|≤H) ∧ (∀ i, ∑ j, |(1-jacobianoMargenes P*T) i j| ≤ 5*(r*M/K)*H) := by
  let e := f.sumMap g
  let H := 3/2+7*Real.sqrt M/γ
  let P := masaBloque (D.submatrix f g)
  let L := 1+masaBloque D+mediaSignada K
  have hKpos : 0<K := by omega
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hKR : 0<(K:ℝ) := by exact_mod_cast hKpos
  have hKc : (K:ℝ)=k+r := by exact_mod_cast hK
  have hd := (margenes_iniciales hK f g hD hu).2.2
  obtain ⟨V,hLV,hV⟩ := inversa_margenes_completos hKpos hD hM hγ hu hg hgap
  refine ⟨V.submatrix e e,?_,?_⟩
  · intro i
    have hh := sum_le_univ_sum_of_nonneg (s:=univ.map e) (fun j => abs_nonneg (V (e i) j))
    simpa using hh.trans (hV (e i))
  · have h1 (i j : Fin k ⊕ Fin k) :
        (1:Matrix (Fin k ⊕ Fin k) _ ℝ) i j = (1:Matrix (Fin K ⊕ Fin K) _ ℝ) (e i) (e j) := by
      simp only [one_apply,e.injective.eq_iff]
    have hP (i j : Fin k ⊕ Fin k) : P i j=masaBloque D (e i) (e j) := by cases i <;> cases j <;> rfl
    have he0 : 0≤1/(2*(k:ℝ))-1/(2*(K:ℝ)) := sub_nonneg.mpr (one_div_le_one_div_of_le
      (by positivity) (by linarith [show 0≤(r:ℝ) by positivity]))
    have hsg (i j : Fin k ⊕ Fin k) :
        |mediaSignada k i j-mediaSignada K (e i) (e j)|=1/(2*(k:ℝ))-1/(2*(K:ℝ)) := by
      change |signoLinea i*signoLinea j/(2*(k:ℝ))-signoLinea (e i)*signoLinea (e j)/(2*(K:ℝ))|=_
      rw [show signoLinea (e i)=signoLinea i from signo_retenido f g i,
        show signoLinea (e j)=signoLinea j from signo_retenido f g j]
      rw [show signoLinea i*signoLinea j/(2*(k:ℝ))-signoLinea i*signoLinea j/(2*(K:ℝ)) =
        signoLinea i*signoLinea j*(1/(2*(k:ℝ))-1/(2*(K:ℝ))) by ring,abs_mul,abs_mul,
        abs_signo,abs_signo,abs_of_nonneg he0,one_mul,one_mul]
    have hp (i : Fin k ⊕ Fin k) : ∑ j, |jacobianoMargenes P i j-L (e i) (e j)| ≤ 2*(r*M/K) := by
      have hdiff (j : Fin k ⊕ Fin k) : jacobianoMargenes P i j-L (e i) (e j) =
          diagonal (defectoLinea P) i j+(mediaSignada k i j-mediaSignada K (e i) (e j)) := by
        simp only [jacobianoMargenes,L,Matrix.add_apply,h1,hP]; ring
      simp_rw [hdiff]
      calc
        _ ≤ ∑ j, (|diagonal (defectoLinea P) i j| + |mediaSignada k i j-mediaSignada K (e i) (e j)|) :=
          sum_le_sum fun _ _ => abs_add_le _ _
        _ = |defectoLinea P i| + (r:ℝ)/K := by
          simp only [hsg,sum_add_distrib,diagonal_apply,apply_ite abs,abs_zero,sum_ite_eq,
            mem_univ,if_true,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
          field_simp
          nlinarith [congrArg (fun x : ℝ => x*k) hKc]
        _ ≤ _ := by
          have hl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg r)) hKR.le
          rw [two_mul]
          exact add_le_add (hd i) (by simpa only [mul_one] using hl)
    have hq (i : Fin k ⊕ Fin k) : ∑ t ∈ (univ.map e)ᶜ, |L (e i) t| ≤ 3*(r*M/K) := by
      let S := univ.map e
      have hcard : Sᶜ.card = 2*r := by simp [S,card_compl,hK]; omega
      have hmass (a b : Fin K ⊕ Fin K) : |masaBloque D a b| ≤ M/K := by
        cases a <;> cases b <;> first
          | exact (abs_of_nonneg (nonneg_of_mem_doublyStochastic hD)).le.trans (hu _ _)
          | simpa [masaBloque] using (div_nonneg (show 0≤M by linarith) hKR.le)
      calc
        _ ≤ ∑ _t ∈ Sᶜ, (M/K + 1/(2*(K:ℝ))) := by
          apply sum_le_sum
          intro t ht
          have hne : e i≠t := by rintro rfl; exact mem_compl.mp ht (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
          simp only [L,Matrix.add_apply,one_apply,if_neg hne,zero_add]
          apply (abs_add_le _ _).trans
          apply add_le_add (hmass _ _)
          simp [mediaSignada,abs_div,abs_mul,abs_signo,abs_of_nonneg hKR.le]
        _ ≤ _ := by
          simp only [sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg r)]
    intro i
    have hh := defecto_inversa_menor e L V (jacobianoMargenes P) hLV (by dsimp [H]; positivity : 0≤H) hV hp hq i
    exact hh.trans_eq (by ring)

end Erdos725.Articulo1

