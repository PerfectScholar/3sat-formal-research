import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsMixedExterior
import ResidualChoiceFrontierMajorityValueSplitTerminalCutReduction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Triple Source encForm encTriple complement_source)
open Merge (Arc)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def guardRows (q : Query) : Form :=
  (Ports.Closure.keys q).map fun x => (x,q.2.1,q.2.2)

def guard (q : Query) : Form := q.1 ++ guardRows q

private theorem key_q (q : Query) : q.2.1 ∈ Ports.Closure.keys q ∧ q.2.2 ∈ Ports.Closure.keys q :=
  ⟨List.mem_dedup.mpr List.mem_cons_self,List.mem_dedup.mpr (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem guarded_names {q : Query} {x : Nat} : x ∈ Pivot.names (guard q) ↔ x ∈ Ports.Closure.keys q := by
  constructor
  · intro visible
    obtain ⟨r,used,whereName⟩ := List.mem_flatMap.mp visible
    rcases List.mem_append.mp used with source | extra
    · exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨r,source,whereName⟩)))
    · obtain ⟨z,key,rfl⟩ := List.mem_map.mp extra
      simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at whereName
      rcases whereName with rfl | rfl | rfl
      · exact key
      · exact (key_q q).1
      · exact (key_q q).2
  · intro key
    exact List.mem_flatMap.mpr ⟨(x,q.2.1,q.2.2),List.mem_append_right _
      (List.mem_map_of_mem key),by simp [Pivot.rowNames]⟩

def GuardedBy (f : Form) (p : Ends) : Prop :=
  p.1 ∈ Pivot.names f ∧ p.2 ∈ Pivot.names f ∧ ∀ x ∈ Pivot.names f,(x,p.1,p.2) ∈ f

theorem guard_offers_anchors (q : Query) : GuardedBy (guard q) q.2 := by
  refine ⟨guarded_names.mpr (key_q q).1,guarded_names.mpr (key_q q).2,fun x live => ?_⟩
  exact List.mem_append_right _ (List.mem_map_of_mem (guarded_names.mp live))

def GloballyMixed (f : Form) : Prop := Mixed f (Pivot.names f)

theorem anchors_capture_mixed {f : Form} {p : Ends} (known : GuardedBy f p) :
    GloballyMixed f ↔ Pinned (f,p) := by
  constructor
  · rintro ⟨a,model,⟨x,xLive,hi⟩,⟨y,yLive,lo⟩⟩
    have separated : a p.1 ≠ a p.2 := by
      intro collapsed
      have every (u : Nat) (live : u ∈ Pivot.names f) : a u = a p.1 := by
        have h := model (u,p.1,p.2) (known.2.2 u live)
        change a u = a p.1 ∨ a u = a p.2 at h
        exact h.elim id (fun onRight => onRight.trans collapsed.symm)
      exact Bool.noConfusion (hi.symm.trans ((every x xLive).trans ((every y yLive).symm.trans lo)))
    cases first : a p.1 <;> cases second : a p.2
    · exact (separated (first.trans second.symm)).elim
    · exact ⟨fun u => !(a u),complement_source model,congrArg Bool.not first,congrArg Bool.not second⟩
    · exact ⟨a,model,first,second⟩
    · exact (separated (first.trans second.symm)).elim
  · rintro ⟨a,model,hi,lo⟩
    exact ⟨a,model,⟨p.1,known.1,hi⟩,⟨p.2,known.2.1,lo⟩⟩

theorem guard_pinned (q : Query) : Pinned (guard q,q.2) ↔ Pinned q := by
  constructor
  · rintro ⟨a,valid,hi,lo⟩
    exact ⟨a,fun r h => valid r (List.mem_append_left _ h),hi,lo⟩
  · rintro ⟨a,model,hi,lo⟩
    refine ⟨a,source_cat.mpr ⟨model,?_⟩,hi,lo⟩
    intro r used
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
    change a x = a q.2.1 ∨ a x = a q.2.2
    rw [hi,lo]
    cases a x <;> simp

theorem guard_exact (q : Query) : GloballyMixed (guard q) ↔ Pinned q :=
  (anchors_capture_mixed (guard_offers_anchors q)).trans (guard_pinned q)

theorem guard_row_count (q : Query) :
    (guard q).length = q.1.length+(Ports.Closure.keys q).length := by
  simp [guard,guardRows]

theorem guarded_graph_diameter {f : Form} {p : Ends} (known : GuardedBy f p)
    {x y : Nat} (xUsed : x ∈ Pivot.names f) (yUsed : y ∈ Pivot.names f) :
    x = y ∨ Arc (Ports.primal f) x y ∨
      ∃ center,Arc (Ports.primal f) x center ∧ Arc (Ports.primal f) center y := by
  have link {v : Nat} (used : v ∈ Pivot.names f) (apart : v ≠ p.1) :
      Arc (Ports.primal f) v p.1 :=
    Ports.primal_link (known.2.2 v used) (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames]) apart
  by_cases xBase : x = p.1
  · subst x
    by_cases yBase : y = p.1
    · exact .inl yBase.symm
    · exact .inr (.inl (link yUsed yBase).symm)
  · by_cases yBase : y = p.1
    · subst y
      exact .inr (.inl (link xUsed xBase))
    · exact .inr (.inr ⟨p.1,link xUsed xBase,(link yUsed yBase).symm⟩)

private abbrev N := encNat
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Q := encQuery

theorem guard_poly : ComputableInPolyTime guard Q F := by
  let q := fst Q N
  let x := snd Q N
  have rows := mapWithInput (f := fun (q : Query) x => (x,q.2.1,q.2.2)) Ports.Closure.keys_poly (x.prod q.snd')
  exact listAppend' (fst F (encPair N N)) rows

def mixedProblem : Set Form := {f | GloballyMixed f}

theorem mixed_reduction : PolyTimeReducible Q F PinnedProblem mixedProblem :=
  ⟨guard,guard_poly,fun q => (guard_exact q).symm⟩

theorem mixed_npHard : NPHard F mixedProblem := pinned_npHard.trans mixed_reduction

def guardedMixedProblem : Set Form := {f | (∃ p, GuardedBy f p) ∧ GloballyMixed f}

theorem guardedMixed_reduction : PolyTimeReducible Q F PinnedProblem guardedMixedProblem :=
  ⟨guard,guard_poly,fun q => by
    change Pinned q ↔ (∃ p,GuardedBy (guard q) p) ∧ GloballyMixed (guard q)
    rw [and_iff_right ⟨q.2,guard_offers_anchors q⟩]
    exact (guard_exact q).symm⟩

theorem guardedMixed_npHard : NPHard F guardedMixedProblem := pinned_npHard.trans guardedMixed_reduction

theorem P_eq_NP_of_mixed_solver (solve : Form → Bool) (native : ComputableInPolyTime solve F encBool)
    (spec : ∀ f, solve f = true ↔ GloballyMixed f) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_pinned_solver (solve ∘ guard) (native.comp guard_poly) (fun q => (spec _).trans (guard_exact q)) enc

theorem P_eq_NP_of_guarded_mixed_solver (solve : Form → Bool) (native : ComputableInPolyTime solve F encBool)
    (spec : ∀ f, (∃ p,GuardedBy f p) → (solve f = true ↔ GloballyMixed f)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_pinned_solver (solve ∘ guard) (native.comp guard_poly)
    (fun q => (spec _ ⟨q.2,guard_offers_anchors q⟩).trans (guard_exact q)) enc

private def freeNameQuery : Query := ([(0,1,1),(2,2,2)],0,1)

theorem free_name_control :
    GloballyMixed freeNameQuery.1 ∧ ¬ Pinned freeNameQuery ∧ ¬ GloballyMixed (guard freeNameQuery) := by
  have witness : GloballyMixed freeNameQuery.1 := by
    refine ⟨fun x => x == 2,?_,⟨2,by decide,rfl⟩,⟨0,by decide,rfl⟩⟩
    intro r used
    simp only [freeNameQuery,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> exact .inl rfl
  have no : ¬ Pinned freeNameQuery := by
    rintro ⟨a,model,hi,lo⟩
    have eq := model (0,1,1) List.mem_cons_self
    exact Bool.noConfusion (hi.symm.trans ((eq.elim id id).trans lo))
  exact ⟨witness,no,fun h => no ((guard_exact _).mp h)⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
