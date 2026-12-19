import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparator

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator

open Merge (Edges)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev W := encList B
private abbrev A := encList W
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev F := SignedSharing.encForm
private abbrev Q := encPair F E
private abbrev X := encPair Q K
private abbrev Y := encPair X W
private abbrev O := encOption B
private abbrev R := encList O

theorem boundaryNames_poly :
    ComputableInPolyTime (fun p : Query × List Nat => boundaryNames p.1 p.2) X K := by
  let data := fst X N
  let x := snd X N
  let pins := data.fst'.snd'
  let pos := bool_or' (beq x pins.fst') (beq x pins.snd')
  have good : ComputableInPolyTime (fun p : (Query × List Nat) × Nat => !Ports.isPort p.1.1.2 p.2)
      (encPair X N) B := bool_not.comp pos
  exact (AutarkyProfile.dedup_poly N).comp (filterWithInput
    (test := fun (p : Query × List Nat) x => !Ports.isPort p.1.2 x) (snd Q K) good)

theorem labels_poly : ComputableInPolyTime (fun p : (Ports.Ends × List Nat) × List Bool =>
    labels p.1.1 p.1.2 p.2) (encPair (encPair E K) W) G := by
  let payload := encPair (encPair E K) W
  let tagged := encPair N B
  let d := fst payload tagged
  let pins := d.fst'.fst'
  let item := snd payload tagged
  have annotated := item.fst'.prod (item.snd'.ite pins.fst' pins.snd')
  have zipped := (zip N B).comp ((fst (encPair E K) W).snd'.prod (snd (encPair E K) W))
  exact mapWithInput (f := fun (p : (Ports.Ends × List Nat) × List Bool) z => (z.1,port p.1.1 z.2))
    zipped annotated

theorem conditioned_poly : ComputableInPolyTime (fun p : (Query × List Nat) × List Bool =>
    conditioned p.1.1 p.1.2 p.2) Y Q := by
  let d := fst X W
  have aliases := labels_poly.comp ((d.fst'.snd'.prod d.snd').prod (snd X W))
  exact IncidentEquality.Batch.renameQuery_poly.comp (d.fst'.prod aliases)

theorem casesAt_poly (width : Nat) : ComputableInPolyTime (casesAt width) K A :=
  listGetDWithInput (const (wordTable width)) (length_list N) []

theorem either_poly : ComputableInPolyTime either R O := by
  have yes := contains (id' (encIn := R)) (const (encOut := O) (some true))
  have no := beq (snd R O) (const (encOut := O) (some false))
  have every := allWithInput (test := fun (_ : List (Option Bool)) r => r == some false) id' no
  exact yes.ite (const (some true)) (every.ite (const (some false)) (const none))

section
attribute [local irreducible] conditioned casesAt either Components.solve boundaryNames

theorem limited_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => limited cap width p.1 p.2) X O := by
  let ks := snd Q K
  have fits := unary_le' ((length_list N).comp ks) (const width)
  have masks := (casesAt_poly width).comp ks
  have ask := (Components.solve_poly cap).comp conditioned_poly
  have all := mapWithInput (f := fun (p : Query × List Nat) w => Components.solve cap (conditioned p.1 p.2 w))
    masks ask
  refine (fits.ite (either_poly.comp all) (const none)).of_enc_eq ?_
  intro p
  simp only [limited,Function.comp_apply,decide_eq_true_eq,localResults]

theorem solve_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => solve cap width p.1 p.2) X O :=
  (limited_poly cap width).comp ((fst Q K).prod boundaryNames_poly)

end

def single (cap : Nat) (q : Query) (v : Nat) : Option Bool := solve cap 1 q [v]

def findSingle (cap : Nat) (q : Query) : Option Nat :=
  (Pivot.names q.1).dedup.find? fun v => (single cap q v).isSome

def autoSolve (cap : Nat) (q : Query) : Option Bool :=
  match Components.solve cap q with
  | some b => some b
  | none => (findSingle cap q).bind (single cap q)

theorem autoSolve_sound {cap : Nat} {q : Query} {b : Bool} (hit : autoSolve cap q = some b) :
    b = true ↔ Pinned q := by
  cases base : Components.solve cap q with
  | some k =>
    have found : k = b := by simpa [autoSolve,base] using hit
    subst b
    exact Components.solve_sound base
  | none =>
    cases chosen : findSingle cap q with
    | none => simp [autoSolve,base,chosen] at hit
    | some v =>
      have answer : solve cap 1 q [v] = some b := by simpa [autoSolve,base,chosen,single] using hit
      exact solve_sound answer

theorem autoSolve_total_at_name {cap : Nat} {q : Query} {v : Nat} (used : v ∈ Pivot.names q.1)
    (can : ∃ b, single cap q v = some b) : ∃ b, autoSolve cap q = some b := by
  cases base : Components.solve cap q with
  | some b => exact ⟨b,by simp [autoSolve,base]⟩
  | none =>
    cases chosen : findSingle cap q with
    | none =>
      unfold findSingle at chosen
      obtain ⟨b,answer⟩ := can
      exact ((List.find?_eq_none.mp chosen) v (List.mem_dedup.mpr used) (by simp [answer])).elim
    | some w =>
      have found : (single cap q w).isSome = true := by
        unfold findSingle at chosen
        exact List.find?_some (p := fun v => (single cap q v).isSome) chosen
      cases answer : single cap q w with
      | none => simp [answer] at found
      | some b => exact ⟨b,by simp [autoSolve,base,chosen,answer]⟩

section
attribute [local irreducible] Components.solve findSingle single

private theorem single_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × Nat => single cap p.1 p.2) (encPair Q N) O := by
  let names := cons' (snd Q N) (const [])
  exact ((solve_poly cap 1).comp ((fst Q N).prod names)).of_enc_eq (fun _ => by unfold single; rfl)

theorem findSingle_poly (cap : Nat) : ComputableInPolyTime (findSingle cap) Q (encOption N) := by
  have available := (AutarkyProfile.dedup_poly N).comp (Pivot.names_poly.comp (fst F E))
  exact (findWithInput (test := fun (q : Query) v => (single cap q v).isSome)
    available (optionIsSome (single_poly cap))).of_enc_eq (fun _ => by unfold findSingle; rfl)

theorem autoSolve_poly (cap : Nat) : ComputableInPolyTime (autoSolve cap) Q O := by
  have fallback := optionElimWithInput (body := fun (q : Query) v => single cap q v)
    (findSingle_poly cap) (const none) (single_poly cap)
  have present := (optionSome B).comp (snd Q B)
  have combined := optionElimWithInput (body := fun (_ : Query) b => some b)
    (Components.solve_poly cap) fallback present
  refine combined.of_enc_eq ?_
  intro q
  unfold autoSolve
  cases Components.solve cap q with
  | some b => rfl
  | none => cases findSingle cap q <;> rfl

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
