import ResidualScopeGuardStarTriangleFreeEncoding

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding

open Cslib.Logic.PL
open Padding (Gadget freshName pad)
open LinearEncoding (Indexed original)

private noncomputable def fill (g : Gadget) : Nat → Bool := Classical.choose g.live

private theorem fill_model (g : Gadget) : g.formula.eval (fill g) = true :=
  Classical.choose_spec g.live

private noncomputable def extend (g : Gadget) (f : CNF Nat) (a : Nat → Bool) (n : Nat) : Bool :=
  if n%2 = 0 then a (n/2) else
    if n%4 = 1 then
      let k := n/4
      (reads ((f.getD (k/3) [],k/3),k%3)).eval a
    else fill g ((n/4)%g.bound)

private theorem extend_original (g : Gadget) (f : CNF Nat) (a : Nat → Bool) (v : Nat) :
    extend g f a (original v) = a v := by
  have even : original v % 2 = 0 := by unfold original; omega
  have quotient : original v / 2 = v := by unfold original; omega
  simp [extend,even,quotient]

private theorem extend_fresh (g : Gadget) (f : CNF Nat) (a : Nat → Bool) (k : Nat) {t : Nat}
    (inside : t < g.bound) : extend g f a (freshName g k t) = fill g t := by
  have even : freshName g k t % 2 ≠ 0 := by unfold freshName; omega
  have tag : freshName g k t % 4 ≠ 1 := by simp [Padding.newName_tag]
  simp [extend,even,tag,(Padding.freshName_decode g k inside).2]

private theorem extend_copy {f : CNF Nat} {s : Site} (hs : s ∈ sites f) (g : Gadget) (a : Nat → Bool) :
    extend g f a (copy s) = (reads s).eval a := by
  obtain ⟨sized,located⟩ := site_mem.mp hs
  have odd : copy s % 2 ≠ 0 := by unfold copy; omega
  have tag : copy s % 4 = 1 := by unfold copy; omega
  have quotient : copy s / 4 = key s := by unfold copy; omega
  have clauseNum : key s / 3 = s.1.2 := by unfold key; omega
  have slotNum : key s % 3 = s.2 := by unfold key; omega
  have fetch : f.getD s.1.2 [] = s.1.1 := by
    rw [List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.mp sized]
    rfl
  simp only [extend,odd,ite_false,tag,ite_true,quotient,clauseNum,slotNum,fetch]

private theorem core_truth (p : Indexed) (a : Nat → Bool) :
    (core p).eval a = true ↔ ∃ j < 3, a (copy (p,j)) = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,yes⟩
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨0,by decide,yes⟩
    · exact ⟨1,by decide,yes⟩
    · exact ⟨2,by decide,yes⟩
  · rintro ⟨j,hj,yes⟩
    refine ⟨(copy (p,j),true),?_,yes⟩
    interval_cases j <;> simp [core]

private theorem link_truth (g : Gadget) (s : Site) (b : Nat → Bool) :
    (link g s).eval b = true ↔ b (copy s) = false ∨ (reads s).eval (b ∘ original) = true ∨
      (guard g s).eval b = true := by
  simp [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]

private theorem all_pads_good (g : Gadget) (f : CNF Nat) (a : Nat → Bool) (s : Site) :
    (pad g (key s)).eval (extend g f a) = true := by
  rw [pad,CNF.eval_relabel]
  have same := CNF.eval_congr (φ := g.formula) (σ := extend g f a ∘ freshName g (key s)) (τ := fill g)
    (fun t hit => extend_fresh g f a (key s) (g.range t hit))
  exact same.trans (fill_model g)

private theorem lifted_model {f : CNF Nat} (g : Gadget) (shape : ∀ r ∈ f, r.length = 3)
    {a : Nat → Bool} (model : f.eval a = true) : (encode g f).eval (extend g f a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with skeletonRow | padRow
  · rcases List.mem_append.mp skeletonRow with fromCore | fromLink
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp fromCore
      have source := List.fst_mem_of_mem_zipIdx hp
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ source)
      obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp hl
      have below := List.getElem?_eq_some_iff.mp atJ
      obtain ⟨bound,eq⟩ := below
      have valid : j < 3 := shape _ source ▸ bound
      have ht : (p,j) ∈ sites f := site_mem.mpr ⟨hp,valid⟩
      exact (core_truth _ _).mpr ⟨j,valid,by
        rw [extend_copy ht,reads_get bound,eq]
        exact beq_iff_eq.mpr yes⟩
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp fromLink
      apply (link_truth _ _ _).mpr
      have agree : extend g f a ∘ original = a := funext (extend_original g f a)
      rw [extend_copy hs,agree]
      cases (reads s).eval a <;> simp
  · obtain ⟨s,_,used⟩ := List.mem_flatMap.mp padRow
    exact (CNF.eval_eq_true_iff ..).mp (all_pads_good g f a s) r used

theorem project_model {f : CNF Nat} {g : Gadget} (shape : ∀ r ∈ f, r.length = 3) {b : Nat → Bool}
    (model : (encode g f).eval b = true) : f.eval (b ∘ original) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp hr
  let p : Indexed := (r,i)
  have present : p ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
  have coreGood := (CNF.eval_eq_true_iff ..).mp model (core p)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem present)))
  obtain ⟨j,bound,value⟩ := (core_truth _ _).mp coreGood
  let s : Site := (p,j)
  have hs : s ∈ sites f := site_mem.mpr ⟨present,bound⟩
  have padGood : (pad g (key s)).eval b = true := (CNF.eval_eq_true_iff ..).mpr fun q hq =>
    (CNF.eval_eq_true_iff ..).mp model q (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨s,hs,hq⟩))
  rw [pad,CNF.eval_relabel] at padGood
  have no : (guard g s).eval b = false := g.forced _ padGood
  have linkGood := (CNF.eval_eq_true_iff ..).mp model (link g s)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs)))
  have trueLit : (reads s).eval (b ∘ original) = true := by
    have or := (link_truth _ _ _).mp linkGood
    have copyGood : b (copy s) = true := value
    simpa [copyGood,no] using or
  have final : j < p.1.length := shape r hr ▸ bound
  exact (Clause.eval_eq_true_iff ..).mpr ⟨reads s,by
    rw [show reads s = p.1[j] from reads_get final]
    exact List.getElem_mem final,beq_iff_eq.mp trueLit⟩

theorem encode_projects {f : CNF Nat} (g : Gadget) (shape : ∀ r ∈ f, r.length = 3) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (encode g f).eval b = true ∧ b ∘ original = a) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,model,rfl⟩
    exact project_model shape model
  · intro model
    exact ⟨extend g f a,lifted_model g shape model,funext (extend_original g f a)⟩

theorem encode_exact {f : CNF Nat} (g : Gadget) (shape : ∀ r ∈ f, r.length = 3) :
    (encode g f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ original,project_model shape model⟩
  · rintro ⟨a,model⟩
    exact ⟨extend g f a,lifted_model g shape model⟩

theorem encode_rows (g : Gadget) (f : CNF Nat) :
    (encode g f).length = (4+3*g.formula.length)*f.length := by
  have siteCount : (sites f).length = 3*f.length := by
    simp [sites,slots,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  have padCount (s : Site) : (pad g (key s)).length = g.formula.length := List.length_map _
  simp [encode,skeleton,List.length_flatMap,padCount,List.map_const',List.sum_replicate,siteCount]
  ring

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
