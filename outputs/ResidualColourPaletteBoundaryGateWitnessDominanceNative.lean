import ResidualColourPaletteBoundaryGateWitnessDominanceSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev OC := encPair O C
private abbrev D := encRows
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev I := encPair B U
private abbrev Is := encList I
private abbrev Flags := encList B
private abbrev SigCode := encPair Flags Flags
private abbrev CensusCode := encPair O (encPair C R)
private abbrev Frames := encPair C Zs
private abbrev Frame := encPair Frames O
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

private theorem contains_poly :
    ComputableInPolyTime (fun p : Clause Nat × Lit => p.1.contains p.2) (encPair R L) B := by
  let q := encPair R L
  have test := beq (fst q L).snd' (snd q L)
  apply (anyWithInput (test := fun (p : Clause Nat × Lit) r => p.2 == r)
    (fst R L) test).of_enc_eq
  intro p
  rw [List.any_beq]

theorem tags_poly : ComputableInPolyTime tags (encPair Flags B) R := by
  let zipped := (zipIdx B).comp (fst Flags B)
  have retain := filterWithInput (test := fun (_ : List (Bool × Nat)) (e : Bool × Nat) => e.1)
    (id' (encIn := Is)) (snd Is I).fst'
  let item := snd (encPair Is B) I
  let index := unary_to_binary.comp item.snd'
  let output := mapWithInput (f := fun (p : List (Bool × Nat) × Bool) (e : Bool × Nat) => (e.2,p.2))
    (fst Is B) (index.prod (fst (encPair Is B) I).snd')
  exact output.comp ((retain.comp zipped).prod (snd Flags B))

theorem features_poly : ComputableInPolyTime features SigCode R := by
  let occurrence := tags_poly.comp ((fst Flags Flags).prod (const true))
  let available := (map bool_not).comp (snd Flags Flags)
  exact listAppend' occurrence (tags_poly.comp (available.prod (const false)))

theorem profile_poly : ComputableInPolyTime profile (encPair CensusCode L) R :=
  features_poly.comp Exchange.signature_poly

theorem profiles_poly : ComputableInPolyTime profiles CensusCode C :=
  mapWithInput (f := fun (q : Exchange.Quotient.Census) (l : Lit) => profile (q,l))
    (snd O (encPair C R)).snd' profile_poly

theorem bank_poly : ComputableInPolyTime bank CensusCode Zs := by
  have index : ComputableInPolyTime (id (α := Row)) (encPair R U) Z :=
    ((fst R U).prod (unary_to_binary.comp (snd R U))).of_enc_eq (fun _ => rfl)
  exact ((map index).comp ((zipIdx R).comp profiles_poly)).of_enc_eq (fun _ => by simp [bank])

theorem dominates_poly : ComputableInPolyTime (fun p : Row × Row => dominates p.1 p.2) (encPair Z Z) B := by
  let q := fst (encPair Z Z) L
  let member := contains_poly.comp (q.fst'.fst'.prod (snd (encPair Z Z) L))
  exact allWithInput (test := fun (p : Row × Row) (x : Lit) => p.1.1.contains x) (snd Z Z).fst' member

private theorem strict_poly :
    ComputableInPolyTime (fun p : Row × Row => Roots.strict dominates p.1 p.2) (encPair Z Z) B := by
  let left := fst Z Z
  let right := snd Z Z
  let reverse := dominates_poly.comp (right.prod left)
  let earlier := binary_lt' left.snd' right.snd'
  exact bool_and' dominates_poly (bool_or' (bool_not.comp reverse) earlier)

private theorem minimal_poly : ComputableInPolyTime (Roots.minimal dominates) Zs Zs := by
  let q := fst (encPair Zs Z) Z
  let prior := strict_poly.comp ((snd (encPair Zs Z) Z).prod q.snd')
  have better := anyWithInput (test := fun (p : List Row × Row) (u : Row) =>
      Roots.strict dominates u p.2) (fst Zs Z) prior
  exact filterWithInput (test := fun (rs : List Row) v => !(rs.any fun u => Roots.strict dominates u v))
    id' (bool_not.comp better)

theorem roots_poly : ComputableInPolyTime roots CensusCode Zs := minimal_poly.comp bank_poly

theorem kept_poly : ComputableInPolyTime kept CensusCode R := by
  let saved := encPair CensusCode Zs
  let env := fst saved Z
  let names := env.fst'.snd'.snd'
  let index := (snd saved Z).snd'
  let value := listGetD_binary (encA := L) (0,false) names index
  have output := mapWithInput (f := fun (p : Exchange.Quotient.Census × List Row) (e : Row) =>
    p.1.2.2.getD e.2 (0,false)) (snd CensusCode Zs) value
  exact output.comp (id'.prod roots_poly)

theorem narrowRow_poly : ComputableInPolyTime narrowRow (encPair R R) R := by
  let q := fst (encPair R R) L
  let member := contains_poly.comp (q.fst'.prod (snd (encPair R R) L))
  have filter := filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains l)
    (snd R R) member
  exact (CanonicalResidual.AutarkyProfile.dedup_poly L).comp filter

theorem project_poly : ComputableInPolyTime project OC C := by
  let p := fst (encPair OC R) R
  let short := narrowRow_poly.comp (p.snd'.prod (snd (encPair OC R) R))
  let result := mapWithInput (f := fun (q : (Oracle × CNF Nat) × Clause Nat) r => narrowRow (q.2,r))
    (fst OC R).snd' short
  exact result.comp (id'.prod (kept_poly.comp Exchange.census_poly))

theorem tryDominance_poly : ComputableInPolyTime tryDominance Frame Result := by
  let raw := fst Frames O
  let o := snd Frames O
  let input := (map Semantic.demand_poly).comp raw.snd'
  let reduced := project_poly.comp (o.prod input)
  exact Exchange.binaryAnswer_poly.comp (raw.fst'.prod reduced)

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly tryDominance_poly Exchange.finish_poly).comp
    (Exchange.attach_poly.comp Latent.openFrame_poly)

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) Generated.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance