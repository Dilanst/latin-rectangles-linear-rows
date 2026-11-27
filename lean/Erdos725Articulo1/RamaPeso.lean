import Erdos725Articulo1.WardMargenes
import Erdos725Articulo1.EcuacionTorre
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Matrix Finset Filter
open scoped Topology
namespace Erdos725.Articulo1

noncomputable def raizVariada {n : ℕ} (p w : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ × (LineaT n → ℝ)) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  raizTorre (p i j*(1-p i j)*Real.exp (x.1*w i j+x.2 (.inl i)+x.2 (.inr j)))

noncomputable def defectoVariado {n : ℕ} (p w : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ × (LineaT n → ℝ)) : LineaT n → ℝ := fun a =>
  (∑ j, masaBloque (raizVariada p w x-p) a j)+(mediaSignada n *ᵥ x.2) a

private theorem raiz_en_centro {p : ℝ} (hp : p<1/2) : raizTorre (p*(1-p))=p := by
  unfold raizTorre
  rw [show 1-4*(p*(1-p))=(1-2*p)^2 by ring,Real.sqrt_sq (by linarith)]
  ring

private theorem derivada_raiz_en_centro {p : ℝ} (hp : p<1/2) :
    HasDerivAt (fun s : ℝ => raizTorre (p*(1-p)*Real.exp s)) (pesoTorre p) 0 := by
  have hu : p*(1-p)<1/4 := by nlinarith only [sq_pos_of_pos (show 0<1/2-p by linarith)]
  have hd := ((derivada_raiz_torre (show p*(1-p)*Real.exp 0<1/4 by rw [Real.exp_zero,mul_one]; exact hu)).comp (0:ℝ)
    ((Real.hasDerivAt_exp 0).const_mul (p*(1-p))))
  rw [Real.exp_zero,mul_one,show 1-4*(p*(1-p))=(1-2*p)^2 by ring,Real.sqrt_sq (by linarith)] at hd
  convert hd using 1
  unfold pesoTorre; ring

private theorem suave_raiz {n : ℕ} (p w : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i j, p i j<1/2) (i j : Fin n) :
    ContDiffAt ℝ 1 (fun x => raizVariada p w x i j) 0 := by
  have ha : (1-4*(p i j*(1-p i j)))≠0 := by nlinarith only [sq_pos_of_pos (show 0<1/2-p i j by linarith [hp i j])]
  simp only [raizVariada,Matrix.of_apply,raizTorre]
  fun_prop (disch := simpa using ha)

private theorem suave_defecto {n : ℕ} (p w : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i j, p i j<1/2) : ContDiffAt ℝ 1 (defectoVariado p w) 0 := by
  apply contDiffAt_pi.mpr
  intro a
  have h (i : Fin n) (j : Fin n) := suave_raiz p w hp i j
  cases a <;> simp [defectoVariado,Fintype.sum_sum_type,masaBloque,Matrix.mulVec,dotProduct] <;> fun_prop

private theorem derivada_recta {n : ℕ} (p w : Matrix (Fin n) (Fin n) ℝ) (hp : ∀ i j,p i j<1/2)
    (u : ℝ) (z : LineaT n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => raizVariada p w (t*u,t • z) i j)
      (pesoTorre (p i j)*(u*w i j+z (.inl i)+z (.inr j))) 0 := by
  have hb := derivada_raiz_en_centro (hp i j)
  rw [← show (0:ℝ)*(u*w i j+z (.inl i)+z (.inr j))=0 from zero_mul _] at hb
  have h := hb.comp (h:=fun t : ℝ => t*(u*w i j+z (.inl i)+z (.inr j)))
    0 (by simpa using (hasDerivAt_id (0:ℝ)).mul_const (u*w i j+z (.inl i)+z (.inr j)))
  simpa only [Function.comp_def,raizVariada,Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc] using h

private theorem accion_de_pesos {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : LineaT n → ℝ)
    (i : LineaT n) : (hessianoAjustado T *ᵥ z) i =
      (∑ j, masaBloque T i j * (z i+z j)) + (mediaSignada n *ᵥ z) i := by
  rw [hessianoAjustado,add_mulVec,add_mulVec]
  simp only [Pi.add_apply,mul_add,sum_add_distrib,← sum_mul]
  congr 2
  simp [mulVec,dotProduct,diagonal_apply,ite_mul]

theorem derivada_defecto_peso {n : ℕ} (p w : Matrix (Fin n) (Fin n) ℝ) (hp : ∀ i j,p i j<1/2)
    (u : ℝ) (z : LineaT n → ℝ) :
    fderiv ℝ (defectoVariado p w) 0 (u,z) =
    let T := p.map pesoTorre
    let g := Sum.elim (fun i => ∑ j, T i j*w i j) (fun j => ∑ i, T i j*w i j)
    u • g + hessianoAjustado T *ᵥ z := by
  dsimp only
  have hf := (suave_defecto p w hp).differentiableAt (by norm_num)
  have hline := (hasDerivAt_id (0:ℝ)).smul_const (u,z)
  have hf0 := hf.hasFDerivAt
  rw [← show (0:ℝ) • (u,z) = 0 from zero_smul _ _] at hf0
  have hl := hf0.comp_hasDerivAt (0:ℝ) (by simpa using hline : HasDerivAt (fun t : ℝ => t • (u,z)) (u,z) 0)
  ext a
  have hc := (hasDerivAt_pi.mp hl) a
  change HasDerivAt (fun t : ℝ => defectoVariado p w (t*u,t • z) a) _ 0 at hc
  have hd (i j : Fin n) := (derivada_recta p w hp u z i j).sub_const (p i j)
  have hpr : HasDerivAt (fun t : ℝ => (mediaSignada n *ᵥ (t • z)) a) ((mediaSignada n *ᵥ z) a) 0 := by
    simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    simpa using (hasDerivAt_id (0:ℝ)).mul_const ((mediaSignada n *ᵥ z) a)
  cases a with
  | inl i =>
    have hs := ((HasDerivAt.sum (u:=univ) (fun j _ => hd i j)).add hpr)
    simp only [Pi.add_def,Finset.sum_apply] at hs
    change HasDerivAt (fun t : ℝ => (∑ j, (raizVariada p w (t*u,t • z) i j-p i j))+
      (mediaSignada n *ᵥ (t • z)) (.inl i)) _ 0 at hs
    have he : (fderiv ℝ (defectoVariado p w) 0 (u,z)) (.inl i) =
        (∑ j, pesoTorre (p i j)*(u*w i j+z (.inl i)+z (.inr j)))+(mediaSignada n *ᵥ z) (.inl i) := by
      simpa only [zero_smul] using hc.unique (by
        simpa [defectoVariado,Fintype.sum_sum_type,masaBloque] using hs)
    rw [he]
    simp [accion_de_pesos,Fintype.sum_sum_type,masaBloque]
    rw [← add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  | inr j =>
    have hs := ((HasDerivAt.sum (u:=univ) (fun i _ => hd i j)).add hpr)
    simp only [Pi.add_def,Finset.sum_apply] at hs
    change HasDerivAt (fun t : ℝ => (∑ i, (raizVariada p w (t*u,t • z) i j-p i j))+
      (mediaSignada n *ᵥ (t • z)) (.inr j)) _ 0 at hs
    have he : (fderiv ℝ (defectoVariado p w) 0 (u,z)) (.inr j) =
        (∑ i, pesoTorre (p i j)*(u*w i j+z (.inl i)+z (.inr j)))+(mediaSignada n *ᵥ z) (.inr j) := by
      simpa only [zero_smul] using hc.unique (by
        simpa [defectoVariado,Fintype.sum_sum_type,masaBloque] using hs)
    rw [he]
    simp [accion_de_pesos,Fintype.sum_sum_type,masaBloque]
    rw [← add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

/-- Rama diferenciable de los pesos en el centro, con la derivada de los dos potenciales. -/
theorem rama_pesos_torre {n : ℕ} (p w : Matrix (Fin n) (Fin n) ℝ) (hp : ∀ i j,p i j<1/2)
    (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det) :
    let T := p.map pesoTorre
    let A := hessianoAjustado T
    let g := Sum.elim (fun i => ∑ j,T i j*w i j) (fun j => ∑ i,T i j*w i j)
    ∃ z : ℝ → (LineaT n → ℝ), z 0=0 ∧ HasDerivAt z (-(A⁻¹ *ᵥ g)) 0 ∧
      ∀ᶠ t in 𝓝 0, defectoVariado p w (t,z t)=0 := by
  dsimp only
  let A := hessianoAjustado (p.map pesoTorre)
  let g := Sum.elim (fun i => ∑ j, pesoTorre (p i j)*w i j) (fun j => ∑ i, pesoTorre (p i j)*w i j)
  let f := defectoVariado p w
  let F := fderiv ℝ f 0
  have hF (u : ℝ) (v : LineaT n → ℝ) : F (u,v)=u • g + A *ᵥ v := derivada_defecto_peso p w hp u v
  have hL (v : LineaT n → ℝ) : F (0,v)=A *ᵥ v := by rw [hF,zero_smul,zero_add]
  have hi (v : LineaT n → ℝ) : A⁻¹ *ᵥ (A *ᵥ v)=v := by rw [mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec]
  have hj (v : LineaT n → ℝ) : A *ᵥ (A⁻¹ *ᵥ v)=v := by rw [mulVec_mulVec,mul_nonsing_inv _ hdet,one_mulVec]
  have hd := suave_defecto p w hp
  have h : IsContDiffImplicitAt 1 f F (0,0) := by
    refine ⟨(hd.differentiableAt (by norm_num)).hasFDerivAt,hd,?_,by decide⟩
    constructor
    · intro v y he
      change F (0,v)=F (0,y) at he
      rw [hL,hL] at he
      exact (hi v).symm.trans ((congrArg (fun x => A⁻¹ *ᵥ x) he).trans (hi y))
    · intro y
      exact ⟨A⁻¹ *ᵥ y, (hL _).trans (hj y)⟩
  let z := h.implicitFunction
  have hz : z 0=0 := h.eventually_implicitFunction_apply_eq.self_of_nhds rfl
  have h0 : f 0=0 := by
    have hk : raizVariada p w 0=p := by
      ext i j
      simpa [raizVariada] using raiz_en_centro (hp i j)
    ext a
    simp [f,defectoVariado,hk,masaBloque]
  have he : ∀ᶠ t in 𝓝 0, f (t,z t)=0 := h.apply_implicitFunction.mono fun t ht => ht.trans h0
  have hz' : HasDerivAt z (deriv z 0) 0 := (h.contDiffAt_implicitFunction.differentiableAt (by norm_num)).hasDerivAt
  have hh := (hasDerivAt_id (0:ℝ)).prodMk hz'
  have hJ : HasFDerivAt f F ((0:ℝ),z 0) := hz.symm ▸ h.hasFDerivAt
  have hdv := hJ.comp_hasDerivAt (0:ℝ) hh
  have hzero : F (1,deriv z 0)=0 := hdv.unique ((hasDerivAt_const 0 (0:LineaT n → ℝ)).congr_of_eventuallyEq he)
  rw [hF,one_smul] at hzero
  have heq : A *ᵥ deriv z 0 = -g := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hzero)
  have hdz : deriv z 0 = -(A⁻¹ *ᵥ g) := by rw [← hi (deriv z 0),heq,mulVec_neg]
  exact ⟨z,hz,hdz ▸ hz',he⟩

/-- Respuesta real de cada casilla al variar el logaritmo de un único peso. -/
theorem derivada_peso_marcado {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i j,p i j<1/2) (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det)
    (e : Fin n × Fin n) :
    let w := Matrix.of fun i j => if (i,j)=e then (1:ℝ) else 0
    ∃ z : ℝ → (LineaT n → ℝ), z 0=0 ∧
      (∀ᶠ t in 𝓝 0, defectoVariado p w (t,z t)=0) ∧
      ∀ i j, HasDerivAt (fun t => raizVariada p w (t,z t) i j) (respuestaWard p (i,j) e) 0 := by
  dsimp only
  let w : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (i,j)=e then 1 else 0
  let A := hessianoAjustado (p.map pesoTorre)
  let τ := pesoTorre (p e.1 e.2)
  let y := A⁻¹ *ᵥ vectorCasilla e
  let g := Sum.elim (fun i => ∑ j,pesoTorre (p i j)*w i j) (fun j => ∑ i,pesoTorre (p i j)*w i j)
  have hg : g=τ • vectorCasilla e := by
    ext a
    obtain ⟨r,c⟩ := e
    cases a with
    | inl i => by_cases hi : i=r <;> simp [g,w,τ,vectorCasilla,Prod.mk.injEq,hi]
    | inr j => by_cases hj : j=c <;> simp [g,w,τ,vectorCasilla,Prod.mk.injEq,hj]
  obtain ⟨z,hz,hz',he⟩ := rama_pesos_torre p w hp hdet
  change HasDerivAt z (-(A⁻¹ *ᵥ g)) 0 at hz'
  rw [hg,mulVec_smul] at hz'
  change HasDerivAt z (-(τ • y)) 0 at hz'
  refine ⟨z,hz,he,?_⟩
  intro i j
  have hy (a : LineaT n) : y a=greenTorre p a (.inl e.1)+greenTorre p a (.inr e.2) := by
    simp [y,A,greenTorre,vectorCasilla,mulVec,dotProduct,Fintype.sum_sum_type,mul_ite]
  have hg' : y (.inl i)+y (.inr j)=greenCasillas p (i,j) e := by
    rw [hy,hy]; dsimp [greenCasillas]; ring
  let s (t : ℝ) := t*w i j+z t (.inl i)+z t (.inr j)
  have hs : s 0=0 := by simp [s,hz]
  have hds : HasDerivAt s (w i j-τ*(y (.inl i)+y (.inr j))) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).mul_const (w i j)).add ((hasDerivAt_pi.mp hz') (.inl i))).add
      ((hasDerivAt_pi.mp hz') (.inr j))
    convert h using 1
    simp
    ring
  have hroot := derivada_raiz_en_centro (hp i j)
  rw [← hs] at hroot
  have hc := hroot.comp (0:ℝ) hds
  change HasDerivAt (fun t : ℝ => raizVariada p w (t,z t) i j)
    (pesoTorre (p i j)*(w i j-τ*(y (.inl i)+y (.inr j)))) 0 at hc
  rw [hg'] at hc
  convert hc using 1
  unfold respuestaWard
  by_cases h : (i,j)=e
  · obtain rfl := h
    simp [w,τ]; ring
  · simp [w,h,τ]; ring

end Erdos725.Articulo1
