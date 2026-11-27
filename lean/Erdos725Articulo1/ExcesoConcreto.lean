import Erdos725Articulo1.GradosSoporte

open Finset PowerSeries

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def tipoCuatro : Composition 2 := ⟨[2],by simp,rfl⟩
private def tipoTres : Composition 2 := ⟨[1,1],by simp,rfl⟩

private theorem tipos_dos : (univ : Finset (Composition 2)) = {tipoCuatro,tipoTres} := by
  have hn : tipoCuatro ≠ tipoTres := by intro h; have := congrArg Composition.blocks h; contradiction
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [composition_card,hn]

private def uniforme (s : Finset ι) (k : ℕ) (i : ι) := if i∈s then k else 0

omit [Fintype ι] in
private theorem grados_cuatro (s : Finset ι) (hs : s.card=1) :
    gradosTipo (j:=1) tipoCuatro s = uniforme s 4 := by
  funext i
  have hl : s.card=tipoCuatro.length := hs
  by_cases hi : i∈s
  · simp only [gradosTipo,dif_pos hl,dif_pos hi,uniforme,if_pos hi]
    have he (a : Fin tipoCuatro.length) : tipoCuatro.blocksFun a = 2 := by fin_cases a; rfl
    rw [he]
  · simp [gradosTipo,hl,hi,uniforme]

omit [Fintype ι] in
private theorem grados_tres (s : Finset ι) (hs : s.card=2) :
    gradosTipo (j:=1) tipoTres s = uniforme s 3 := by
  funext i
  have hl : s.card=tipoTres.length := hs
  by_cases hi : i∈s
  · simp only [gradosTipo,dif_pos hl,dif_pos hi,uniforme,if_pos hi]
    have he (a : Fin tipoTres.length) : tipoTres.blocksFun a = 1 := by fin_cases a <;> rfl
    rw [he]
  · simp [gradosTipo,hl,hi,uniforme]

private theorem peso_uniforme (s : Finset ι) (k : ℕ) : pesoGrados (uniforme s k) = (phi k : ℝ)^s.card := by
  classical
  unfold pesoGrados uniforme
  simp [apply_ite,primeros_phi.1]

private noncomputable def elegidos (s : Finset ι) := (univ : Finset ι).toList.filter (fun a => a∈s)

private theorem elegidos_toFinset (s : Finset ι) : (elegidos s).toFinset = s := by
  ext i
  simp [elegidos]

private theorem largo_elegidos (s : Finset ι) : (elegidos s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (show (elegidos s).Nodup from univ.nodup_toList.filter _),
    elegidos_toFinset]

private theorem patas_uniforme (s : Finset ι) (k : ℕ) :
    patasGrados (uniforme s k) = (elegidos s).flatMap (fun a => List.replicate k a) := by
  let l := (univ : Finset ι).toList
  change l.flatMap (fun i => List.replicate (uniforme s k i) i) =
    (l.filter (fun i => i∈s)).flatMap (fun i => List.replicate k i)
  induction l with
  | nil => simp
  | cons a l ih => by_cases hi : a∈s <;> simpa [uniforme,hi] using ih

private theorem elegidos_uno (a : ι) : elegidos {a} = [a] := by
  have hl : (elegidos {a}).length=1 := by simp [largo_elegidos]
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hl
  have he := elegidos_toFinset ({a} : Finset ι)
  rw [hb] at he
  simpa [hb] using he

private theorem elegidos_dos (a b : ι) (h : a≠b) :
    elegidos {a,b} = [a,b] ∨ elegidos {a,b} = [b,a] := by
  have hl : (elegidos {a,b}).length=2 := by simp [largo_elegidos,h]
  obtain ⟨x,y,hxy⟩ := List.length_eq_two.mp hl
  have h1 : a=x ∨ a=y := by
    have he : a∈elegidos {a,b} := by simp [elegidos]
    simpa [hxy] using he
  have h2 : b=x ∨ b=y := by
    have he : b∈elegidos {a,b} := by simp [elegidos]
    simpa [hxy] using he
  grind

private theorem dos_veces {T : Type*} [AddCommMonoid T] (w : Finset ι → T) :
    (∑ a, ∑ b ∈ univ.erase a, w {a,b}) = 2 • ∑ s ∈ (univ : Finset ι).powersetCard 2, w s := by
  classical
  let off := (univ : Finset (ι×ι)).filter (fun q => q.2≠q.1)
  let f (q : ι×ι) : Finset ι := {q.1,q.2}
  have he : (∑ a, ∑ b ∈ univ.erase a, w {a,b}) = ∑ q ∈ off, w (f q) := by
    rw [show off = _ from rfl,sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [← sum_filter]
    have hh : univ.erase a = (univ : Finset ι).filter (fun b => b≠a) := by ext; simp
    rw [hh]
  have hf (q : ι×ι) (hq : q∈off) : f q ∈ (univ : Finset ι).powersetCard 2 := by
    have hn := (mem_filter.mp hq).2
    simp [f,Ne.symm hn]
  rw [he,← sum_fiberwise_of_maps_to' hf w, Finset.smul_sum]
  apply sum_congr rfl
  intro s hs
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
  have hset : off.filter (fun q => f q = {a,b}) = {(a,b),(b,a)} := by
    ext ⟨x,y⟩
    simp only [off,f,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨hn,hp⟩
      have hx : x=a ∨ x=b := by
        have : x∈({a,b}:Finset ι) := hp ▸ (by simp : x∈({x,y}:Finset ι))
        simpa using this
      have hy : y=a ∨ y=b := by
        have : y∈({a,b}:Finset ι) := hp ▸ (by simp : y∈({x,y}:Finset ι))
        simpa using this
      grind
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [hab,Ne.symm hab,Finset.pair_comm]
  rw [hset,sum_const]
  simp [hab]

private theorem termino_cuatro (Cen : ι → ι → PowerSeries ℝ) (a : ι) :
    terminoGrados Cen 2 (gradosTipo (j:=1) tipoCuatro {a}) =
      algebraMap ℚ (PowerSeries ℝ) (phi 4) * wick Cen 2 [a,a,a,a] := by
  rw [grados_cuatro _ (by simp), terminoGrados,peso_uniforme,patas_uniforme,elegidos_uno]
  simp [IsScalarTower.algebraMap_apply ℚ ℝ (PowerSeries ℝ)]

private theorem termino_tres (Cen : ι → ι → PowerSeries ℝ) (hsim : ∀ a b, Cen a b = Cen b a)
    (a b : ι) (hab : a≠b) : terminoGrados Cen 3 (gradosTipo (j:=1) tipoTres {a,b}) =
      algebraMap ℚ (PowerSeries ℝ) (phi 3 ^ 2) * wick Cen 3 [a,a,a,b,b,b] := by
  rw [grados_tres _ (by simp [hab]), terminoGrados,peso_uniforme,patas_uniforme]
  have he : C ((phi 3 : ℝ)^({a,b} : Finset ι).card) =
      algebraMap ℚ (PowerSeries ℝ) (phi 3^2) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℝ (PowerSeries ℝ)]
    simp [hab]
  rw [he]
  rcases elegidos_dos a b hab with hl | hl
  · rw [hl]; rfl
  · rw [hl]
    change _ * wick Cen 3 [b,b,b,a,a,a] = _
    rw [wick_tres_tres,wick_tres_tres,hsim b a]
    ring

/-- Identificación de la primera clase extraída de la serie completa con los momentos
cuártico y cúbico-cúbico [ap_estatica.tex:15–19]. -/
theorem clase_exceso_uno (Cen : ι → ι → PowerSeries ℝ) (hsim : ∀ a b, Cen a b = Cen b a) :
    claseExceso Cen 1 = claseUno Cen := by
  classical
  have hn : tipoCuatro ≠ tipoTres := by intro h; have := congrArg Composition.blocks h; contradiction
  let w (s : Finset ι) := terminoGrados Cen 3 (gradosTipo (j:=1) tipoTres s)
  have h3 : (∑ a, ∑ b ∈ univ.erase a, algebraMap ℚ (PowerSeries ℝ) (phi 3^2/2) *
      wick Cen 3 [a,a,a,b,b,b]) = C (1/2 : ℝ) * ∑ a, ∑ b ∈ univ.erase a, w {a,b} := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [show w {a,b} = _ from termino_tres Cen hsim a b (Ne.symm (mem_erase.mp hb).1), ← mul_assoc]
    have he : C (1/2 : ℝ) = algebraMap ℚ (PowerSeries ℝ) (1/2) := by
      rw [IsScalarTower.algebraMap_apply ℚ ℝ (PowerSeries ℝ)]
      norm_num
    rw [he,← map_mul]
    congr 2
    ring
  have hhalf : C (1/2 : ℝ) * (2 : PowerSeries ℝ) = 1 := by
    rw [← map_ofNat C 2,← map_mul]
    norm_num
  rw [dos_veces,nsmul_eq_mul,Nat.cast_ofNat,← mul_assoc,hhalf,one_mul] at h3
  rw [claseExceso,show (univ : Finset (Composition (2*1))) = {tipoCuatro,tipoTres} from tipos_dos,
    sum_insert (by simpa using hn),sum_singleton]
  change (∑ s ∈ (univ : Finset ι).powersetCard 1, terminoGrados Cen 2 (gradosTipo (j:=1) tipoCuatro s)) +
    (∑ s ∈ (univ : Finset ι).powersetCard 2, w s) = _
  rw [powersetCard_one,sum_map,← h3]
  simp [claseUno,termino_cuatro]

/-- La corrección diagonal proviene de incluir los pares de índices iguales en la suma. -/
theorem clase_exceso_uno_formula (Cen : ι → ι → PowerSeries ℝ) (hsim : ∀ a b, Cen a b = Cen b a) :
    claseExceso Cen 1 =
    (∑ a, algebraMap ℚ (PowerSeries ℝ) (-3/4) * Cen a a ^ 2) +
    (∑ a, ∑ b, (algebraMap ℚ (PowerSeries ℝ) (1/3) * Cen a b ^ 3 +
      algebraMap ℚ (PowerSeries ℝ) (1/2) * Cen a a * Cen a b * Cen b b)) -
    ∑ a, algebraMap ℚ (PowerSeries ℝ) (5/6) * Cen a a ^ 3 :=
  (clase_exceso_uno Cen hsim).trans (claseUno_eq Cen)

end Erdos725.Articulo1.Diagramas
