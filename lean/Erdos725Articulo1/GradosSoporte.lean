import Erdos725Articulo1.ClasesWick
import Erdos725Articulo1.SerieWick

open Finset

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def soporteGrados (d : ι → ℕ) := univ.filter (fun i => 0 < d i)

private noncomputable def enumSoporte (s : Finset ι) : ↥s ≃ Fin s.card :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable def enumTipo {k : ℕ} (s : Finset ι) (h : s.card=k) : ↥s ≃ Fin k :=
  (enumSoporte s).trans (finCongr h)

/-- La composición asigna sus bloques a los índices del soporte mediante una enumeración fija. -/
noncomputable def gradosTipo {j : ℕ} (c : Composition (2*j)) (s : Finset ι) (a : ι) : ℕ :=
  if hs : s.card=c.length then
    if ha : a∈s then c.blocksFun (enumTipo s hs ⟨a,ha⟩) + 2 else 0
  else 0

theorem soporte_tipo {j : ℕ} (c : Composition (2*j)) (s : Finset ι) (hs : s.card=c.length) :
    soporteGrados (gradosTipo c s) = s := by
  classical
  ext i
  by_cases hi : i∈s <;> simp [soporteGrados,gradosTipo,hs,hi]

omit [Fintype ι] in
theorem grados_tipo_validos {j : ℕ} (c : Composition (2*j)) (s : Finset ι) (hs : s.card=c.length)
    (a : ι) : gradosTipo c s a = 0 ∨ 3 ≤ gradosTipo c s a := by
  by_cases ha : a∈s
  · right
    have hh := c.blocks_pos (c.blocksFun_mem_blocks (enumTipo s hs ⟨a,ha⟩))
    simp only [gradosTipo,dif_pos hs,dif_pos ha]
    omega
  · left; simp [gradosTipo,hs,ha]

theorem suma_grados_tipo {j : ℕ} (c : Composition (2*j)) (s : Finset ι) (hs : s.card=c.length) :
    ∑ i, gradosTipo c s i = 2*(c.length+j) := by
  classical
  have he : (∑ i, gradosTipo c s i) = ∑ i : ↥s, gradosTipo c s i := by
    rw [Finset.sum_coe_sort]
    exact (sum_subset (subset_univ _) (fun i _ hi => by simp [gradosTipo,hs,hi])).symm
  rw [he]
  simp only [gradosTipo,dif_pos hs,dif_pos (Subtype.prop _)]
  rw [sum_add_distrib,(enumTipo s hs).sum_comp c.blocksFun,c.sum_blocksFun]
  simp [hs]
  omega

omit [DecidableEq ι] in
theorem suma_soporte (d : ι → ℕ) :
    (∑ i : ↥(soporteGrados d), d i) = ∑ i, d i := by
  rw [Finset.sum_coe_sort]
  apply sum_subset (subset_univ _)
  intro i _ hi
  simpa [soporteGrados] using hi

omit [DecidableEq ι] in
private theorem resta_sumada (d : ι → ℕ) (hv : ∀ i, d i=0 ∨ 3≤d i) :
    (∑ i : ↥(soporteGrados d), (d i-2)) + 2*(soporteGrados d).card = ∑ i, d i := by
  let s := soporteGrados d
  have hh (i : ↥s) : (d i-2)+2 = d i := by
    have hi : 0<d i := (mem_filter.mp i.property).2
    rcases hv i with hz | h3 <;> omega
  have he := congrArg (fun f : ↥s → ℕ => ∑ i, f i) (funext hh)
  change (∑ i : ↥s, ((d i-2)+2)) = (∑ i : ↥s, d i) at he
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at he
  simpa [s,Nat.mul_comm] using he.trans (suma_soporte d)

omit [DecidableEq ι] in
theorem soporte_le_pares (d : ι → ℕ) (hv : ∀ i, d i=0 ∨ 3≤d i) {p : ℕ}
    (hp : ∑ i, d i = 2*p) : (soporteGrados d).card ≤ p := by
  have he := (resta_sumada d hv).trans hp
  omega

private noncomputable def compDeGrados (d : ι → ℕ) (hv : ∀ i, d i=0 ∨ 3≤d i)
    {p j : ℕ} (hp : ∑ i, d i = 2*p) (hs : (soporteGrados d).card+j=p) : Composition (2*j) where
  blocks := List.ofFn (fun k : Fin (soporteGrados d).card => d ((enumSoporte _).symm k).val - 2)
  blocks_pos := by
    intro x hx
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
    let i := (enumSoporte (soporteGrados d)).symm k
    have hi : 0<d i := (mem_filter.mp i.property).2
    rcases hv i with hz | h3 <;> change 0 < d i - 2 <;> omega
  blocks_sum := by
    rw [List.sum_ofFn, (enumSoporte _).symm.sum_comp (fun i => d i.val-2)]
    have he := (resta_sumada d hv).trans hp
    omega

omit [DecidableEq ι] in
private theorem largo_comp_de_grados (d : ι → ℕ) (hv : ∀ i, d i=0 ∨ 3≤d i)
    {p j : ℕ} (hp : ∑ i, d i = 2*p) (hs : (soporteGrados d).card+j=p) :
    (compDeGrados d hv hp hs).length = (soporteGrados d).card := by
  simp [compDeGrados,Composition.length]

private theorem recupera_grados (d : ι → ℕ) (hv : ∀ i, d i=0 ∨ 3≤d i)
    {p j : ℕ} (hp : ∑ i, d i = 2*p) (hs : (soporteGrados d).card+j=p) :
    gradosTipo (compDeGrados d hv hp hs) (soporteGrados d) = d := by
  let s := soporteGrados d
  let c := compDeGrados d hv hp hs
  have he : s.card=c.length := (largo_comp_de_grados d hv hp hs).symm
  funext a
  by_cases ha : a ∈ s
  · have hi : 0<d a := (mem_filter.mp ha).2
    rcases hv a with hz | h3
    · omega
    · change gradosTipo c s a = d a
      simp only [gradosTipo,dif_pos he,dif_pos ha]
      simp [c, compDeGrados,Composition.blocksFun,enumTipo, s, Nat.sub_add_cancel (by omega : 2≤d a)]
  · have hz : d a=0 := by simpa [s,soporteGrados] using ha
    change gradosTipo c s a = _
    simp [gradosTipo,he,ha,hz]

omit [Fintype ι] in
private theorem inyecta_composicion {j : ℕ} (s : Finset ι) (c c' : Composition (2*j))
    (hs : s.card=c.length) (hs' : s.card=c'.length) (h : gradosTipo c s = gradosTipo c' s) : c=c' := by
  have hh : c.blocks.length = c'.blocks.length := hs.symm.trans hs'
  apply Composition.ext
  apply List.ext_getElem hh
  intro i hi hi'
  let a := (enumSoporte s).symm ⟨i, lt_of_lt_of_eq (show i<c.length from hi) hs.symm⟩
  have he := congrFun h a.val
  simp only [gradosTipo,dif_pos hs,dif_pos hs',dif_pos a.property, Nat.add_right_cancel_iff] at he
  simpa [Composition.blocksFun,enumTipo,a] using he

noncomputable def pesoGrados (d : ι → ℕ) : ℝ := ((∏ i, phi (d i) : ℚ) : ℝ)
noncomputable def patasGrados (d : ι → ℕ) : List ι :=
  (univ : Finset ι).toList.flatMap (fun i => List.replicate (d i) i)

omit [DecidableEq ι] in
theorem longitud_patas (d : ι → ℕ) : (patasGrados d).length = ∑ i, d i := by
  simp [patasGrados,List.length_flatMap,Finset.sum_map_toList]

omit [DecidableEq ι] in
theorem peso_grados_le (d : ι → ℕ) : |pesoGrados d| ≤ 1 := by
  have he : |∏ i, phi (d i)| ≤ (1:ℚ) := by
    rw [abs_prod]
    exact prod_le_one (fun i _ => abs_nonneg _) (fun i _ => abs_phi_le_uno _)
  unfold pesoGrados
  exact_mod_cast he

noncomputable def terminoGrados (C : ι → ι → PowerSeries ℝ) (p : ℕ) (d : ι → ℕ) : PowerSeries ℝ :=
  PowerSeries.C (pesoGrados d) * wick C p (patasGrados d)

private def buenos (p j : ℕ) : Finset (ι → Fin (2*p+1)) :=
  univ.filter (fun g => (∑ i, (g i).val) = 2*p ∧ (∀ i, (g i).val=0 ∨ 3≤(g i).val) ∧
    (soporteGrados (fun i => (g i).val)).card+j=p)

private def tipos (ι : Type*) [Fintype ι] [DecidableEq ι] (p j : ℕ) :
    Finset (Composition (2*j) × Finset ι) :=
  univ.filter (fun cs => cs.2.card=cs.1.length ∧ cs.1.length+j=p)

private noncomputable def decodifica {p j : ℕ} (cs : Composition (2*j) × Finset ι)
    (h : cs ∈ tipos ι p j) (i : ι) : Fin (2*p+1) := by
  have hh := (mem_filter.mp h).2
  have hs := suma_grados_tipo cs.1 cs.2 hh.1
  exact ⟨gradosTipo cs.1 cs.2 i,Nat.lt_succ_of_le
    ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (hs.trans (by rw [hh.2])))⟩

/-- Bijección ponderada, con p pares y exceso j fijos. No se impone orden a las etiquetas
en la evaluación de Wick: la reconstrucción recupera la asignación original punto por punto. -/
theorem reindexa_grados {T : Type*} [AddCommMonoid T] (p j : ℕ) (f : (ι → ℕ) → T) :
    (∑ g ∈ buenos (ι:=ι) p j, f (fun i => (g i).val)) =
      ∑ cs ∈ tipos ι p j, f (gradosTipo cs.1 cs.2) := by
  classical
  symm
  apply sum_bij (fun cs h => decodifica cs h)
  · intro cs h
    obtain ⟨hs,hp⟩ := (mem_filter.mp h).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (∑ i, gradosTipo cs.1 cs.2 i) = 2*p ∧ _ ∧ _
    refine ⟨(suma_grados_tipo _ _ hs).trans (by rw [hp]),grados_tipo_validos _ _ hs,?_⟩
    change (soporteGrados (gradosTipo cs.1 cs.2)).card+j=p
    rw [soporte_tipo _ _ hs,hs,hp]
  · rintro ⟨c,s⟩ h ⟨c',s'⟩ h' he
    have hs : s.card=c.length := (mem_filter.mp h).2.1
    have hs' : s'.card=c'.length := (mem_filter.mp h').2.1
    have hh : gradosTipo c s = gradosTipo c' s' := funext (fun i => congrArg Fin.val (congrFun he i))
    have hss := (soporte_tipo c s hs).symm.trans
      ((congrArg soporteGrados hh).trans (soporte_tipo c' s' hs'))
    subst s'
    rw [inyecta_composicion s c c' hs hs' hh]
  · intro g hg
    let d (i : ι) := (g i).val
    obtain ⟨hp,hv,hs⟩ := (mem_filter.mp hg).2
    let c := compDeGrados d hv hp hs
    have he : (soporteGrados d).card=c.length := (largo_comp_de_grados d hv hp hs).symm
    have ht : (c,soporteGrados d) ∈ tipos ι p j :=
      mem_filter.mpr ⟨mem_univ _,he,he ▸ hs⟩
    refine ⟨(c,soporteGrados d),ht,?_⟩
    funext i
    exact Fin.ext (congrFun (recupera_grados d hv hp hs) i)
  · intro cs _
    rfl

/-- Parte de la clase de exceso j correspondiente a p pares. -/
noncomputable def claseSeparada (C : ι → ι → PowerSeries ℝ) (p j : ℕ) : PowerSeries ℝ :=
  ∑ c : Composition (2*j), ∑ s ∈ (univ : Finset ι).powersetCard c.length,
    if c.length+j=p then terminoGrados C (c.length+j) (gradosTipo c s) else 0

private theorem buenos_eq_clase (C : ι → ι → PowerSeries ℝ) (p j : ℕ) :
    (∑ g ∈ buenos (ι:=ι) p j, terminoGrados C p (fun i => (g i).val)) = claseSeparada C p j := by
  classical
  rw [reindexa_grados,tipos,sum_filter,Fintype.sum_prod_type,claseSeparada]
  apply sum_congr rfl
  intro c _
  by_cases hh : c.length+j=p
  · have hs : (univ : Finset (Finset ι)).filter (fun s => s.card=c.length) =
        (univ : Finset ι).powersetCard c.length := by ext s; simp
    simp only [hh,if_true,and_true]
    rw [← sum_filter,hs]
  · simp [hh]

omit [DecidableEq ι] in
private theorem peso_cero (d : ι → ℕ) (h : ¬∀ i, d i=0 ∨ 3≤d i) : pesoGrados d = 0 := by
  classical
  push_neg at h
  obtain ⟨i,h1,h2⟩ := h
  change ((∏ i, phi (d i) : ℚ) : ℝ) = 0
  have he : phi (d i)=0 := by
    rcases (show d i=1 ∨ d i=2 by omega) with h | h <;> simp [h,primeros_phi]
  rw [prod_eq_zero (mem_univ i) he]
  norm_num

private theorem terminos_por_grados (C : ι → ι → PowerSeries ℝ) (p : ℕ) :
    terminosPares (univ : Finset ι).toList C p = ∑ g : ι → Fin (2*p+1),
      if (∑ i, (g i).val) = 2*p then terminoGrados C p (fun i => (g i).val) else 0 := by
  classical
  unfold terminosPares
  apply sum_congr (by ext; simp)
  intro g _
  let d (i : ι) := (g i).val
  change (if (patasGrados d).length=2*p then
    algebraMap ℚ (PowerSeries ℝ) (((univ : Finset ι).toList.map (fun i => phi (d i))).prod) *
    wick C p (patasGrados d) else 0) = _
  rw [longitud_patas,Finset.prod_map_toList]
  have hc : algebraMap ℚ (PowerSeries ℝ) (∏ i, phi (d i)) = PowerSeries.C (pesoGrados d) :=
    IsScalarTower.algebraMap_apply ℚ ℝ (PowerSeries ℝ) _
  simp only [hc,terminoGrados,d]

/-- Reindexación exacta del p-ésimo sumando de la serie de Wick por soporte y composición. -/
theorem terminos_por_exceso (C : ι → ι → PowerSeries ℝ) (p : ℕ) :
    terminosPares (univ : Finset ι).toList C p = ∑ j ∈ range (p+1), claseSeparada C p j := by
  classical
  rw [terminos_por_grados]
  simp_rw [← buenos_eq_clase,buenos,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  let d (i : ι) := (g i).val
  change (if (∑ i, d i)=2*p then terminoGrados C p d else 0) =
    ∑ j ∈ range (p+1), if (∑ i, d i)=2*p ∧ (∀ i, d i=0 ∨ 3≤d i) ∧ (soporteGrados d).card+j=p
      then terminoGrados C p d else 0
  by_cases hsum : (∑ i, d i)=2*p
  · by_cases hv : ∀ i, d i=0 ∨ 3≤d i
    · have hvp := soporte_le_pares d hv hsum
      simp only [hsum,hv,true_and,if_true]
      symm
      rw [sum_eq_single (p-(soporteGrados d).card)]
      · simp [Nat.add_sub_of_le hvp]
      · intro j _ hj; exact if_neg (by omega)
      · simp
    · simp [hsum,hv,terminoGrados,peso_cero d hv]
  · simp [hsum]

/-- La clase completa de exceso j de la serie de Wick. -/
noncomputable def claseExceso (C : ι → ι → PowerSeries ℝ) (j : ℕ) : PowerSeries ℝ :=
  ∑ c : Composition (2*j), ∑ s ∈ (univ : Finset ι).powersetCard c.length,
    terminoGrados C (c.length+j) (gradosTipo c s)

theorem clase_mayorada {K j : ℕ} (hK : 0<K) (hj : 0<j) (hc : Fintype.card ι=2*K)
    {r a b : ℝ} (hr : 0≤r) (ha : 1≤a) (hab : 2*a≤b^2) (C : ι → ι → PowerSeries ℝ)
    (hC : ∀ i t, Mayorada r (C i t) (a/K)) :
    Mayorada r (claseExceso C j) ((192*a^2*b^2*j/K)^j/2) := by
  apply suma_por_composiciones hK hj hc hr ha hab C hC
    (fun c s => patasGrados (gradosTipo c s)) _ (fun c s => pesoGrados (gradosTipo c s))
  · intro c s; exact peso_grados_le _
  · intro c s hs
    rw [longitud_patas,suma_grados_tipo c s hs]

theorem suma_clase_separada (C : ι → ι → PowerSeries ℝ) (j N : ℕ) (hN : 3*j ≤ N) :
    (∑ p ∈ range (N+1), claseSeparada C p j) = claseExceso C j := by
  classical
  unfold claseSeparada claseExceso
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single (c.length+j)]
  · simp
  · intro p _ hp; exact if_neg hp.symm
  · intro h
    have hl := c.length_le
    simp only [mem_range,not_lt] at h
    omega

theorem clase_separada_homogenea (C : ι → ι → PowerSeries ℝ) (z : PowerSeries ℝ) (p j : ℕ) :
    claseSeparada (fun a b => z*C a b) p j = z^p * claseSeparada C p j := by
  classical
  unfold claseSeparada
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  split_ifs with hp
  · rw [hp]
    simp only [terminoGrados,wick_homogeneo]
    ring
  · rw [mul_zero]

theorem exceso_mayor_que_pares (C : ι → ι → PowerSeries ℝ) {p j : ℕ} (h : p<j) :
    claseSeparada C p j = 0 := by
  classical
  have he (c : Composition (2*j)) : c.length+j≠p := by omega
  simp [claseSeparada,he]

theorem coef_clase_por_pares (D : ι → ι → PowerSeries ℝ) (j n : ℕ) :
    PowerSeries.coeff n (claseExceso (fun a b => PowerSeries.X * D a b) j) =
      ∑ p ∈ range (n+1), PowerSeries.coeff n (claseSeparada (fun a b => PowerSeries.X * D a b) p j) := by
  rw [← suma_clase_separada _ j (max n (3*j)) (le_max_right _ _),map_sum]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (le_max_left _ _)))
  intro p _ hp
  rw [mem_range,not_lt] at hp
  rw [clase_separada_homogenea,PowerSeries.coeff_X_pow_mul',if_neg (by omega)]

/-- Identificación, orden por orden, de la serie completa con la suma de las clases acotadas
por la estimación de composiciones. -/
theorem coef_serie_por_exceso (D : ι → ι → PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (serieDiagramas (univ : Finset ι).toList D) =
      ∑ j ∈ range (n+1), PowerSeries.coeff n (claseExceso (fun a b => PowerSeries.X * D a b) j) := by
  rw [coef_serieDiagramas _ _ (le_refl n),map_sum]
  simp_rw [terminos_por_exceso,map_sum,coef_clase_por_pares]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_subset (range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hp))))
  intro j _ hj
  have he : p<j := by simpa only [mem_range,not_lt] using hj
  rw [exceso_mayor_que_pares _ he,map_zero]

end Erdos725.Articulo1.Diagramas
