import ResidualCNFParityEliminationNative

/-! Verify proposed independent XOR definitions against the supplied clauses. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def bindingPresent (f : CNF Nat) (d : Binding) : Bool :=
  (header [d]).all f.contains

def checkBinding (defs : List Binding) (f : CNF Nat) (d : Binding) : Bool :=
  (((lookup defs d.1 == some d) && !(lookup defs d.2.1).isSome) &&
    !(lookup defs d.2.2).isSome) && bindingPresent f d

def validate (defs : List Binding) (f : CNF Nat) : Bool :=
  defs.all (checkBinding defs f)

theorem validate_exact (defs : List Binding) (f : CNF Nat) :
    validate defs f = true ↔ Independent defs ∧ header defs ⊆ f := by
  simp only [validate,List.all_eq_true,checkBinding,bindingPresent,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff]
  constructor
  · intro verified
    refine ⟨⟨fun d hd => (verified d hd).1.1.1,fun d hd => ?_,fun d hd => ?_⟩,?_⟩
    · simpa using (verified d hd).1.1.2
    · simpa using (verified d hd).1.2
    · intro r hr
      obtain ⟨d,used,fromDef⟩ := List.mem_flatMap.mp hr
      have inOne : r ∈ header [d] := List.mem_flatMap.mpr ⟨d,by simp,fromDef⟩
      exact List.contains_iff_mem.mp ((verified d used).2 r inOne)
  · rintro ⟨independent,contained⟩ d used
    refine ⟨⟨⟨independent.output d used,by simp [independent.left d used]⟩,
      by simp [independent.right d used]⟩,?_⟩
    intro r one
    obtain ⟨e,only,fromDef⟩ := List.mem_flatMap.mp one
    have same := List.mem_singleton.mp only
    subst e
    exact List.contains_iff_mem.mpr (contained (List.mem_flatMap.mpr ⟨d,used,fromDef⟩))

def checkedProjectThree (defs : List Binding) (f : CNF Nat) : CNF Nat :=
  if validate defs f then projectThree defs f else f

theorem checkedProjectThree_sat (defs : List Binding) (f : CNF Nat) :
    (checkedProjectThree defs f).Satisfiable ↔ f.Satisfiable := by
  unfold checkedProjectThree
  split
  · rename_i yes
    obtain ⟨valid,present⟩ := (validate_exact defs f).mp yes
    exact projectThree_sat valid present
  · rfl

private abbrev encCheck := encPair encProject encBinding
private abbrev encRow := BatchBinary.encRow

private theorem testRows_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2.all p.1.contains)
      (encPair encCNF encCNF) encBool := by
  let input := encPair encCNF encCNF
  let ctx := fst input encRow
  let row := snd input encRow
  have hasClause : ComputableInPolyTime (fun q : CNF Nat × Clause Nat => q.1.contains q.2)
      (encPair (encList encRow) encRow) encBool :=
    contains (fst (encList encRow) encRow) (snd (encList encRow) encRow)
  exact allWithInput (encA := encRow) (test := fun (p : CNF Nat × CNF Nat) r => p.1.contains r)
    (snd encCNF encCNF) (hasClause.comp (ctx.fst'.prod row))

theorem bindingPresent_poly :
    ComputableInPolyTime (fun p : CNF Nat × Binding => bindingPresent p.1 p.2)
      (encPair encCNF encBinding) encBool := by
  have one := header_poly.comp (cons' (snd encCNF encBinding) (const []))
  exact testRows_poly.comp ((fst encCNF encBinding).prod one)

set_option maxHeartbeats 650000 in
private theorem checkBinding_poly :
    ComputableInPolyTime (fun p : (List Binding × CNF Nat) × Binding => checkBinding p.1.1 p.1.2 p.2)
      encCheck encBool := by
  let ctx := fst encProject encBinding
  let d := snd encProject encBinding
  have output := lookup_poly.comp (ctx.fst'.prod d.fst')
  have left := lookup_poly.comp (ctx.fst'.prod d.snd'.fst')
  have right := lookup_poly.comp (ctx.fst'.prod d.snd'.snd')
  have eq := decide_eq' output ((optionSome encBinding).comp d)
  have key : ComputableInPolyTime (fun p : (List Binding × CNF Nat) × Binding =>
      lookup p.1.1 p.2.1 == some p.2) encCheck encBool :=
    eq.of_enc_eq (fun _ => by
      apply congrArg (fun b => encBool b)
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq,Function.comp_apply])
  have present := bindingPresent_poly.comp (ctx.snd'.prod d)
  exact bool_and' (bool_and'
    (bool_and' key (bool_not.comp (optionIsSome left))) (bool_not.comp (optionIsSome right))) present

theorem validate_poly :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => validate p.1 p.2) encProject encBool :=
  allWithInput (encA := encBinding) (test := fun (p : List Binding × CNF Nat) d => checkBinding p.1 p.2 d)
    (fst encDefinitions encCNF) checkBinding_poly

theorem checkedProjectThree_poly :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => checkedProjectThree p.1 p.2) encProject encCNF :=
  validate_poly.ite projectThree_poly (snd encDefinitions encCNF)

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.checkedProjectThree_sat
#print axioms CanonicalResidual.ParityElimination.checkedProjectThree_poly
