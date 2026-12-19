import ResidualTernaryControlEliminationEntry
import CslibFrontier.Logics.Propositional.CNF.Majority

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString

theorem singleton_model (r : Row) (a : Assignment) :
    Model (blockFor [r] r.2.1) a ↔ (literals r.1).eval a = true := by
  have same : groupRows [r] r.2.1 = [r] := by simp [groupRows]
  unfold Model blockFor
  rw [same,specialize_exact,specialize_exact,source_eval]
  simp only [List.forall_mem_singleton]
  generalize value a r.1 = p
  obtain ⟨x,y,z⟩ := p
  cases r.2.2 <;> cases x <;> cases y <;> cases z <;> simp [allowed,holdsSource]

private def repair (a : Assignment) (l : Literal Nat) (v : Nat) : Bool :=
  if v = l.1 then l.2 else a v

private theorem median_repairs (a : Assignment) (x y z : Literal Nat)
    (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1) :
    median (repair a x) (repair a y) (repair a z) = a := by
  funext v
  by_cases hx : v = x.1
  · have hy : v ≠ y.1 := fun h => xy (hx.symm.trans h)
    have hz : v ≠ z.1 := fun h => xz (hx.symm.trans h)
    simp only [median,repair,ite_eq_left hx,ite_eq_right hy,ite_eq_right hz]
    cases x.2 <;> cases a v <;> rfl
  by_cases hy : v = y.1
  · have hz : v ≠ z.1 := fun h => yz (hy.symm.trans h)
    simp only [median,repair,ite_eq_right hx,ite_eq_left hy,ite_eq_right hz]
    cases y.2 <;> cases a v <;> rfl
  by_cases hz : v = z.1
  · simp only [median,repair,ite_eq_right hx,ite_eq_right hy,ite_eq_left hz]
    cases z.2 <;> cases a v <;> rfl
  · simp only [median,repair,ite_eq_right hx,ite_eq_right hy,ite_eq_right hz]
    cases a v <;> rfl

theorem distinct_singleton_declines (r : Row) (xy : r.1.1.1 ≠ r.1.2.1.1)
    (xz : r.1.1.1 ≠ r.1.2.2.1) (yz : r.1.2.1.1 ≠ r.1.2.2.1) :
    summary [] (blockFor [r] r.2.1) = none := by
  cases eq : summary [] (blockFor [r] r.2.1) with
  | none => rfl
  | some f =>
    exfalso
    have rep (a) : f.eval a = true ↔ (literals r.1).eval a = true := by
      rw [summary_exact eq,singleton_model]
      simp
    let x := r.1.1
    let y := r.1.2.1
    let z := r.1.2.2
    let a (v : Nat) : Bool := if v = y.1 then !y.2 else if v = z.1 then !z.2 else !x.2
    have hit (l) (hl : l ∈ literals r.1) : f.eval (repair a l) = true :=
      (rep _).mpr ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [repair]⟩)
    have viaMajority := (isPolymorphism_majority_iff _).mp (CNF.isPolymorphism_majority (summary_binary eq))
      (repair a x) (hit x (by simp [x,literals])) (repair a y) (hit y (by simp [y,literals]))
      (repair a z) (hit z (by simp [z,literals]))
    rw [median_repairs a x y z xy xz yz] at viaMajority
    have sat := (rep a).mp viaMajority
    have h₁ : (r.1.1).eval a = false := by simp [a,x,y,z,Literal.eval,xy,xz]
    have h₂ : (r.1.2.1).eval a = false := by simp [a,y,Literal.eval]
    have h₃ : (r.1.2.2).eval a = false := by simp [a,y,z,Literal.eval,Ne.symm yz]
    simp only [literals,Clause.eval_cons,Clause.eval_nil,h₁,h₂,h₃,Bool.false_or,Bool.false_eq_true] at sat

namespace Examples

def target : Clause Nat := [(0,true),(1,true),(2,true)]

def cascade : CNF Nat :=
  [target,[(1,true),(0,true),(2,true)],[(1,true),(0,true),(2,false)]]

def openControl : CNF Nat := [target]

private def targetRow : Row := (((0,true),(1,true),(2,true)),(0,false))

private def partner (b : Bool) : Row := (((1,true),(0,true),(2,b)),(1,false))

private def firstBlock : Block := blockFor [targetRow] 0

private def secondBlock : Block := blockFor [partner true,partner false] 1

private theorem cascade_start : prepare cascade = ([],[firstBlock,secondBlock]) := by decide +kernel

private theorem open_start : prepare openControl = ([],[firstBlock]) := by decide +kernel

private theorem blocked : summary [] firstBlock = none :=
  distinct_singleton_declines targetRow (by decide) (by decide) (by decide)

private theorem partner_model (a : Assignment) :
    Model secondBlock a ↔ a 0 = true ∨ a 1 = true := by
  have rows : groupRows [partner true,partner false] 1 = [partner true,partner false] := rfl
  rw [secondBlock,Model,blockFor,rows,specialize_exact,specialize_exact]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [partner,allowed,value,Literal.eval,h₀,h₁,h₂]

private theorem partner_passes : ∃ f, summary [] secondBlock = some f := by
  let g : CNF Nat := [[(0,true),(1,true)]]
  have wide : SemanticJointPivot.Binary g := by
    intro r hr
    have eq : r = [(0,true),(1,true)] := List.mem_singleton.mp hr
    subst r
    simp
  have rep (a : Assignment) :
      g.eval a = true ↔ (CNF.eval a ([] : CNF Nat)) = true ∧ Model secondBlock a := by
    rw [partner_model]
    simp [g,Literal.eval,Clause.eval_cons,CNF.eval_cons]
  have eligible := summary_complete (f := []) (b := secondBlock) (by simp [SemanticJointPivot.Binary])
    (specialize_width (groupRows [partner true,partner false] 1) (fun _ => false))
    (specialize_width (groupRows [partner true,partner false] 1) (fun _ => true)) wide rep
  cases h : summary [] secondBlock with
  | none => simp [h] at eligible
  | some f => exact ⟨f,rfl⟩

private theorem first_after {f : CNF Nat} (ok : summary [] secondBlock = some f) :
    ∃ g, summary f firstBlock = some g := by
  have width := summary_binary ok
  have target' (a : Assignment) (ha : f.eval a = true) : Model firstBlock a := by
    have hp := (partner_model a).mp ((summary_exact ok a).mp ha).2
    apply (singleton_model targetRow a).mpr
    rcases hp with x | y
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,true),by simp [targetRow,literals],x⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(1,true),by simp [targetRow,literals],y⟩
  have eligible := summary_complete (f := f) (b := firstBlock) width
    (specialize_width (groupRows [targetRow] 0) (fun _ => false))
    (specialize_width (groupRows [targetRow] 0) (fun _ => true)) width
    (fun a => ⟨fun h => ⟨h,target' a h⟩,And.left⟩)
  cases h : summary f firstBlock with
  | none => simp [h] at eligible
  | some g => exact ⟨g,rfl⟩

theorem staged_elimination :
    (prepare cascade).1 = [] ∧ (prepare cascade).2 = [firstBlock,secondBlock] ∧
    summary [] firstBlock = none ∧ (step (prepare cascade)).2 = [firstBlock] ∧
    (close (prepare cascade)).2 = [] := by
  obtain ⟨f,good⟩ := partner_passes
  obtain ⟨g,next⟩ := first_after good
  have apart : firstBlock ≠ secondBlock := by decide +kernel
  have step₁ : step (prepare cascade) = (f,[firstBlock]) := by
    rw [cascade_start]
    have first : pick ([],[firstBlock,secondBlock]) = some secondBlock := by simp [pick,blocked,good]
    rw [step,first]
    simp [applyBlock,good,discard,apart]
  have step₂ : step (f,[firstBlock]) = (g,[]) := by
    have first : pick (f,[firstBlock]) = some firstBlock := by simp [pick,next]
    rw [step,first]
    simp [applyBlock,next,discard]
  refine ⟨congrArg Prod.fst cascade_start,congrArg Prod.snd cascade_start,blocked,congrArg Prod.snd step₁,?_⟩
  have len : (prepare cascade).2.length = 2 := by rw [cascade_start]; rfl
  rw [close,len]
  change (step (step (prepare cascade))).2 = []
  rw [step₁,step₂]

private theorem accepts_if_fit (k : Nat) (f : CNF Nat) (fits : (close (prepare f)).2.length ≤ k)
    (sat : Holds (prepare f) (fun _ => true)) : attempt k f = some true := by
  have proof := rounds_reach (prepare f) (prepare f).2.length
  have hs := (reach_holds proof (fun _ => true)).mpr sat
  have valid : CheckedInput (close (prepare f)) := close_checked (load_checked _)
  have base : TwoSAT.solve (close (prepare f)).1 = true :=
    (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨valid.1,_,hs.1⟩)
  have answer := (words_exact valid).mpr ⟨_,hs⟩
  simp only [attempt,finish,base,ite_true,ite_eq_left fits,answer]

theorem matched_outcomes :
    decideCNF 0 cascade = some true ∧
    (close (prepare openControl)).2 = [firstBlock] ∧ attempt 0 openControl = none ∧
    attempt 1 openControl = some true := by
  have clear : (close (prepare cascade)).2 = [] := staged_elimination.2.2.2.2
  have accepts := accepts_if_fit 0 cascade (by simp [clear])
    ((prepare_exact cascade _).mpr (by decide +kernel))
  have openPick : pick ([],[firstBlock]) = none := by simp [pick,blocked]
  have fixed : close (prepare openControl) = ([],[firstBlock]) := by
    rw [open_start,close,Function.iterate_fixed (show step ([],[firstBlock]) = _ by simp [step,openPick])]
  refine ⟨by simp [decideCNF,accepts],congrArg Prod.snd fixed,?_,?_⟩
  · have ok : TwoSAT.solve ([] : CNF Nat) = true := by decide +kernel
    simp [attempt,finish,fixed,ok]
  · exact accepts_if_fit 1 openControl (by simp [fixed])
      ((prepare_exact openControl _).mpr (by decide +kernel))

end Examples

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
