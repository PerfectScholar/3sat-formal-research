import ResidualScopeGuardMiddleCutBarrier

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def acceptedInput (p : GuardManyChains.Instance) : Prop :=
  GuardManyChains.Shape p ∧ normalize p = p.1 ∧ solve p = none

def fixedSAT : Set GuardManyChains.Instance := {p | acceptedInput p ∧ p.1.Satisfiable}

def fixedCheck (p : GuardManyChains.Instance) : Bool :=
  GuardManyChains.shapeCheck p && ((normalize p == p.1) && (solve p == none))

theorem fixedCheck_exact (p : GuardManyChains.Instance) : fixedCheck p = true ↔ acceptedInput p := by
  simp [fixedCheck,acceptedInput,GuardManyChains.shapeCheck_exact,Bool.and_eq_true]

def acceptingSource : CNF Nat := [[(0,true),(1,true),(2,true)]]

def rejectingSource : CNF Nat := GuardAnchorChoice.impossible

private theorem acceptingSyntax : acceptingSource.IsExactThreeDistinct ∧ acceptingSource ≠ [] := by
  decide +kernel

private theorem rejectingSyntax : rejectingSource.IsExactThreeDistinct ∧ rejectingSource ≠ [] := by
  decide +kernel

private theorem acceptingSat : acceptingSource.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

private theorem rejectingUnsat : ¬ rejectingSource.Satisfiable := by
  rintro ⟨a,model⟩
  let c : Clause Nat := [(0,!(a 0)),(1,!(a 1)),(2,!(a 2))]
  have listed : c ∈ rejectingSource := by
    cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
      simp [c,rejectingSource,GuardAnchorChoice.impossible,h₀,h₁,h₂]
  have out := (CNF.eval_eq_true_iff ..).mp model c listed
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [c,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,h₂] at out

def source (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then (if f.isEmpty then acceptingSource else f) else rejectingSource

def reduce (f : CNF Nat) : GuardManyChains.Instance := GuardManyChains.encode (source f)

theorem source_shape (f : CNF Nat) : (source f).IsExactThreeDistinct ∧ source f ≠ [] := by
  unfold source
  split
  · rename_i valid
    split
    · exact acceptingSyntax
    · rename_i live
      exact ⟨(EUThreeSAT.syntaxCheck_iff f).mp valid,fun h => live ((List.isEmpty_iff).mpr h)⟩
  · exact rejectingSyntax

theorem source_exact (f : CNF Nat) : (source f).Satisfiable ↔ f ∈ EUThreeSAT := by
  cases parsed : EUThreeSAT.syntaxCheck f with
  | false =>
    have bad : ¬ f.IsExactThreeDistinct := fun h => Bool.false_ne_true (parsed.symm.trans ((EUThreeSAT.syntaxCheck_iff _).mpr h))
    simp [source,parsed,rejectingUnsat,EUThreeSAT,bad]
  | true =>
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp parsed
    cases f with
    | nil =>
      have emptySat : CNF.Satisfiable ([] : CNF Nat) := ⟨fun _ => false,rfl⟩
      simp [source,parsed,acceptingSat,EUThreeSAT,shape,emptySat]
    | cons c cs => simp [source,parsed,EUThreeSAT,shape]

theorem reduce_promised (f : CNF Nat) : acceptedInput (reduce f) := by
  obtain ⟨exactWidth,live⟩ := source_shape f
  exact ⟨GuardManyChains.encode_shape (fun r hr => (exactWidth r hr).1),normalize_encoded exactWidth,
    solve_declines_encoded exactWidth live⟩

theorem reduce_exact (f : CNF Nat) : reduce f ∈ fixedSAT ↔ f ∈ EUThreeSAT := by
  have eq := GuardManyChains.encode_satisfiable (f := source f) (fun r hr => ((source_shape f).1 r hr).1)
  change (acceptedInput (reduce f) ∧ (reduce f).1.Satisfiable) ↔ f ∈ EUThreeSAT
  exact (and_iff_right (reduce_promised f)).trans (eq.trans (source_exact f))

private abbrev C := encCNF
private abbrev B := encBool
private abbrev Q := GuardManyChains.encInstance

theorem source_poly : ComputableInPolyTime source C C := by
  have empty : ComputableInPolyTime (fun f : CNF Nat => f.isEmpty) C B := by fun_prop
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (empty.ite (const acceptingSource) id') (const rejectingSource)

theorem reduce_poly : ComputableInPolyTime reduce C Q := GuardManyChains.encode_poly.comp source_poly

theorem fixedCheck_poly : ComputableInPolyTime fixedCheck Q B := by
  have same := beq normalize_poly (fst C C)
  have empty := beq solve_poly (const none)
  exact bool_and' GuardManyChains.shapeCheck_poly (bool_and' same empty)

theorem fixed_npComplete : NPComplete Q fixedSAT := by
  have lower : NPHard Q fixedSAT := EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩
  have upper : PolyTimeReducible Q C fixedSAT ThreeSAT := by
    refine ⟨fun p => if fixedCheck p then p.1 else ([[]] : CNF Nat),fixedCheck_poly.ite (fst C C) (const [[]]),?_⟩
    intro p
    change (acceptedInput p ∧ p.1.Satisfiable) ↔ (if fixedCheck p then p.1 else ([[]] : CNF Nat)) ∈ ThreeSAT
    cases h : fixedCheck p with
    | true =>
      have fixed := (fixedCheck_exact p).mp h
      change (acceptedInput p ∧ p.1.Satisfiable) ↔ ((∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable)
      exact ⟨fun x => ⟨x.1.1.width,x.2⟩,fun x => ⟨fixed,x.2⟩⟩
    | false =>
      have absent : ¬ acceptedInput p := fun yes => Bool.false_ne_true (h.symm.trans ((fixedCheck_exact p).mpr yes))
      simp [absent,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,lower⟩

theorem P_eq_NP_if_fixed_decided (decide : GuardManyChains.Instance → Bool)
    (native : ComputableInPolyTime decide Q B)
    (exact_ : ∀ p, acceptedInput p → (decide p = true ↔ p.1.Satisfiable)) {X : Type} (enc : X ↪ List Bool) :
    P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨decide ∘ reduce,native.comp reduce_poly,fun f => ?_⟩
    have test : ((reduce f).1.Satisfiable ↔ f ∈ EUThreeSAT) :=
      ((and_iff_right (reduce_promised f) : (acceptedInput (reduce f) ∧ (reduce f).1.Satisfiable) ↔ _).symm).trans
        (reduce_exact f)
    exact ((exact_ (reduce f) (reduce_promised f)).trans test).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Barrier
