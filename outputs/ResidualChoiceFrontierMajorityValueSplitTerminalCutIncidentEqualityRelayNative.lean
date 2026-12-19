import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityRelayProjection

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay

open SignedSharing (Form Triple encForm encTriple)
open Merge (Edges)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Ports.Closure (cleaned tautology)

set_option maxHeartbeats 1300000

private abbrev N := encNat
private abbrev T := encTriple
private abbrev F := encForm
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev B := encBool
private abbrev Q := encPair F E
private abbrev P := encPair F N
private abbrev L := encPair N B
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow

theorem pair_poly : ComputableInPolyTime (fun p : Triple × Triple => pair p.1 p.2) (encPair T T) G := by
  let H := encPair T T
  let I := encPair H N
  let r := fst T T
  let s := snd T T
  have midpoint := Wires.tailOf_poly.comp (r.prod s.fst')
  have previous := Wires.tailOf_poly.comp ((fst H N).snd'.prod (snd H N))
  have emit := cons' ((snd I N).prod (fst I N).fst'.snd'.fst') (const (encOut := G) ([] : Edges))
  have after := optionElimWithInput (body := fun (p : (Triple × Triple) × Nat) x => [(x,p.1.2.1)])
    previous (const []) emit
  have packed := optionElimWithInput (body := fun (p : Triple × Triple) mid =>
      (Wires.tailOf p.2 mid).elim [] fun x => [(x,p.2.1)])
    midpoint (const []) after
  refine packed.of_enc_eq ?_
  rintro ⟨r,s⟩
  cases h : Wires.tailOf r s.1 with
  | none => simp [pair,h]
  | some x => cases ht : Wires.tailOf s x <;> simp [pair,h,ht]

theorem conditionalAt_poly : ComputableInPolyTime (fun p : Form × Nat => conditionalAt p.1 p.2) P G := by
  let I := encPair P T
  let q := fst P T
  let t := snd P T
  have centers := filterWithInput (test := fun (p : Form × Nat) r => r.1 == p.2)
    (fst F N) (beq t.fst' q.snd')
  have row := flatMapWithInput (f := fun (p : (Form × Nat) × Triple) r => pair p.2 r) q.fst'
    (pair_poly.comp ((fst I T).snd'.prod (snd I T)))
  exact flatMapWithInput (f := fun (p : Form × Nat) r => p.1.flatMap (pair r)) centers row

theorem transitions_poly : ComputableInPolyTime (fun p : Form × Nat => transitions p.1 p.2) P G := by
  let root := snd F N
  exact cons' (root.prod root) (listAppend' Batch.learnedAt_poly conditionalAt_poly)

theorem directedFormula_poly : ComputableInPolyTime directedFormula G C := by
  let a := fst N N
  let b := snd N N
  have one : ComputableInPolyTime (fun e : Nat × Nat => Merge.edgeClause e.1 e.2) E R :=
    cons' (a.prod (const false)) (cons' (b.prod (const true)) (const []))
  exact map one

theorem liveAt_poly : ComputableInPolyTime (fun p : Form × Nat => liveAt p.1 p.2) P R :=
  TwoSAT.computableInPolyTime_reach (directedFormula_poly.comp transitions_poly)
    ((snd F N).prod (const true))

theorem foundAt_poly : ComputableInPolyTime (fun p : Form × Nat => foundAt p.1 p.2) P G := by
  let context := fst P L
  let l := snd P L
  let root := context.snd'
  have visible := filterWithInput (test := fun (p : Form × Nat) (l : Literal Nat) => l.2 && p.2 != l.1)
    liveAt_poly (bool_and' l.snd' (ComputableInPolyTime.bne root l.fst'))
  have paired := mapWithInput (f := fun (p : Form × Nat) (l : Literal Nat) => (p.2,l.1))
    visible (root.prod l.fst')
  exact (AutarkyProfile.dedup_poly E).comp paired

theorem proposals_poly : ComputableInPolyTime proposals F G :=
  flatMapWithInput (f := foundAt) ((AutarkyProfile.dedup_poly N).comp Pivot.names_poly) foundAt_poly

set_option maxHeartbeats 510000 in
theorem renamed_poly : ComputableInPolyTime renamed Q Q := by
  have proposalsOn : ComputableInPolyTime (fun q : Query => proposals q.1) Q G :=
    proposals_poly.comp (fst F E)
  have aliasesOn : ComputableInPolyTime (fun q : Query => Batch.aliases (proposals q.1)) Q G :=
    Batch.aliases_poly.comp proposalsOn
  have withAliases : ComputableInPolyTime (fun q : Query => (q,Batch.aliases (proposals q.1))) Q (encPair Q G) :=
    (id' (encIn := Q)).prod aliasesOn
  exact (Batch.renameQuery_poly.comp withAliases).of_enc_eq (fun _ => rfl)

theorem trim_poly : ComputableInPolyTime trim Q Q := by
  let a := fst N E
  let tail := snd N E
  have flag : ComputableInPolyTime tautology T B := bool_or' (beq a tail.fst') (beq a tail.snd')
  have clean : ComputableInPolyTime cleaned F F := filter (bool_not.comp flag)
  exact (clean.comp (fst F E)).prod (snd F E)

theorem prepare_poly : ComputableInPolyTime prepare Q Q := trim_poly.comp renamed_poly

theorem execute_poly : ComputableInPolyTime execute Q Q := Batch.execute_poly.comp prepare_poly

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have fast := Wires.solve_poly.comp execute_poly
  have run := optionElimWithInput (body := fun (_ : Query) b => some b) fast Wires.solve_poly
    ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : Wires.solve (execute q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
