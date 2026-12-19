import ResidualColourPaletteBoundaryGateWitnessExchangeSolver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows build_poly)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev OR := encPair O R
private abbrev OC := encPair O C
private abbrev ORows := encPair O (encPair C R)
private abbrev Test := encPair O (encPair C (encPair R R))
private abbrev MoveCode := encPair Test L
private abbrev D := encRows
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev Frames := encPair C Zs
private abbrev Frame := encPair Frames O
private abbrev CachedCode := encPair Frame C
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

private theorem contains_poly {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × α => p.1.contains p.2) (encPair (encList enc) enc) B := by
  let q := encPair (encList enc) enc
  have test := beq (fst q enc).snd' (snd q enc)
  apply (anyWithInput (test := fun (p : List α × α) r => p.2 == r)
    (fst (encList enc) enc) test).of_enc_eq
  intro p
  rw [List.any_beq]

theorem affected_poly : ComputableInPolyTime affected (encPair C R) C := by
  let q := fst (encPair C R) R
  let hitRow := hit_poly.comp (q.snd'.prod (snd (encPair C R) R))
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) r => !hit (p.2,r))
    (fst C R) (bool_not.comp hitRow)

theorem coversEach_poly : ComputableInPolyTime coversEach (encPair C L) B := by
  let q := fst (encPair C L) R
  let inRow := (contains_poly L).comp ((snd (encPair C L) R).prod q.snd')
  exact allWithInput (test := fun (p : CNF Nat × Lit) r => r.contains p.2) (fst C L) inRow

theorem fits_poly : ComputableInPolyTime fits (encPair OR L) B := by
  let arg := encPair OR L
  let input := fst OR L
  let t := snd OR L
  have self := Generated.conflict_poly.comp (input.fst'.prod (t.prod t))
  let q := fst arg L
  let u := snd arg L
  let o := q.fst'.fst'
  let l := q.snd'
  let toward := bool_not.comp (Generated.conflict_poly.comp (o.prod (l.prod u)))
  let away := bool_not.comp (Generated.conflict_poly.comp (o.prod (u.prod l)))
  have others := allWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) u =>
      !conflict (p.1.1,p.2,u) && !conflict (p.1.1,u,p.2))
    input.snd' (bool_and' toward away)
  exact bool_and' (bool_not.comp self) others

theorem menu_poly : ComputableInPolyTime menu MoveCode Test := by
  let p := fst Test L
  let released := Generated.removeLiteral_poly.comp (p.snd'.snd'.fst'.prod (snd Test L))
  let left := fst MoveCode R
  let q := left.fst'
  let keep := snd MoveCode R
  let privateRows := affected_poly.comp (q.snd'.fst'.prod keep)
  have operation := q.fst'.prod (privateRows.prod (keep.prod q.snd'.snd'.snd'))
  exact operation.comp (id'.prod released)

theorem offer_poly : ComputableInPolyTime offer (encPair Test L) B := by
  let q := fst Test L
  let t := snd Test L
  let cover := coversEach_poly.comp (q.snd'.fst'.prod t)
  let pair := fits_poly.comp ((q.fst'.prod q.snd'.snd'.fst').prod t)
  apply (cover.ite pair (const false)).of_enc_eq
  intro p
  cases h : coversEach (p.1.2.1,p.2) <;> simp [offer,h]

theorem repairMenu_poly : ComputableInPolyTime repairMenu Test B := by
  let bad := clashes_poly.comp ((fst O (encPair C (encPair R R))).prod
    (snd O (encPair C (encPair R R))).snd'.fst')
  have options := anyWithInput (test := fun (q : Menu) t => offer (q,t))
    (snd O (encPair C (encPair R R))).snd'.snd' offer_poly
  apply (bad.ite (const false) options).of_enc_eq
  intro p
  cases h : clashes (p.1,p.2.2.1) <;> simp [repairMenu,h]

theorem repair_poly : ComputableInPolyTime repair Test B :=
  anyWithInput (test := fun (q : Probe) p => repairMenu (menu (q,p)))
    (snd O (encPair C (encPair R R))).snd'.fst' (repairMenu_poly.comp menu_poly)

theorem repairCatalog_poly : ComputableInPolyTime repairCatalog ORows B := by
  let p := snd O (encPair C R)
  let candidates := ((CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)).comp p.fst'
  exact repair_poly.comp ((fst O (encPair C R)).prod (p.fst'.prod (p.snd'.prod candidates)))

attribute [local irreducible] pick

theorem checkWithRepair_poly : ComputableInPolyTime checkWithRepair OC Result := by
  let rows := snd O C
  let empty := (contains_poly R).comp (rows.prod (const []))
  let p := fst OC R
  let pins := snd OC R
  let bad := clashes_poly.comp (p.fst'.prod pins)
  let fail := bool_not.comp (repairCatalog_poly.comp (p.fst'.prod (p.snd'.prod pins)))
  have choose : ComputableInPolyTime (fun q : (Oracle × CNF Nat) × Clause Nat =>
      if clashes (q.1.1,q.2) && !repairCatalog (q.1.1,q.1.2,q.2) then none else some true)
      (encPair OC R) Result := by
    apply (bad.ite (fail.ite (const (encOut := Result) none) (const (some true)))
      (const (some true))).of_enc_eq
    intro q
    cases h : clashes (q.1.1,q.2) <;> simp [h]
  exact empty.ite (const (some false)) (choose.comp (id'.prod (pick_poly.comp rows)))

private abbrev CensusCode := ORows
private abbrev Flags := encList B
private abbrev SignatureCode := encPair Flags Flags
private abbrev EntryCode := encPair L SignatureCode
private abbrev Bank := encList EntryCode

theorem census_poly : ComputableInPolyTime Quotient.census OC CensusCode := by
  let rows := snd O C
  let alphabet := ((CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)).comp rows
  exact (fst O C).prod (rows.prod alphabet)

theorem signature_poly : ComputableInPolyTime Quotient.signature (encPair CensusCode L) SignatureCode := by
  let arg := encPair CensusCode L
  let q := fst CensusCode L
  let p := fst arg R
  let check := (contains_poly L).comp ((snd arg R).prod p.snd')
  let incidence := mapWithInput
    (f := fun (q : Quotient.Census × Lit) (r : Clause Nat) => r.contains q.2) q.snd'.fst' check
  let a := fst arg L
  let edge := Generated.conflict_poly.comp (a.fst'.fst'.prod (a.snd'.prod (snd arg L)))
  let neighbors := mapWithInput (f := fun (q : Quotient.Census × Lit) x => conflict (q.1.1,q.2,x))
    q.snd'.snd' edge
  exact incidence.prod neighbors

theorem entries_poly : ComputableInPolyTime Quotient.entries CensusCode Bank :=
  mapWithInput (f := fun (q : Quotient.Census) l => (l,Quotient.signature (q,l)))
    (snd O (encPair C R)).snd' ((snd CensusCode L).prod signature_poly)

theorem reduceBank_poly : ComputableInPolyTime Quotient.reduceBank Bank Bank := by
  let arg := encPair Bank EntryCode
  let equal := beq (fst arg EntryCode).snd'.snd' (snd arg EntryCode).snd'
  exact eraseDupsByWithInput (r := fun (_ : List Quotient.Entry) x y => x.2 == y.2) id' equal

theorem representatives_poly : ComputableInPolyTime Quotient.representatives CensusCode R :=
  (map (fst L SignatureCode)).comp (reduceBank_poly.comp entries_poly)

theorem projectRow_poly : ComputableInPolyTime Quotient.projectRow (encPair R R) R := by
  let q := fst (encPair R R) L
  let keep := (contains_poly L).comp (q.snd'.prod (snd (encPair R R) L))
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l) (fst R R) keep

theorem project_poly : ComputableInPolyTime Quotient.project OC C := by
  let arg := encPair OC R
  let saved := fst arg R
  let maprow := projectRow_poly.comp (saved.snd'.prod (snd arg R))
  let rows := mapWithInput (f := fun (p : (Oracle × CNF Nat) × Clause Nat) r => Quotient.projectRow (p.2,r))
    (fst OC R).snd' maprow
  exact rows.comp (id'.prod (representatives_poly.comp census_poly))

theorem attach_poly : ComputableInPolyTime attach Frames Frame :=
  id'.prod (build_poly.comp (fst C Zs))

theorem binaryAnswer_poly : ComputableInPolyTime binaryAnswer (encPair C C) Result := by
  let size := unary_le' (length_list L) (const 2)
  let short := allWithInput (test := fun (_ : CNF Nat × CNF Nat) r =>
    Decidable.decide (r.length ≤ 2)) (snd C C) (size.comp (snd (encPair C C) R))
  let conf := (build_poly.comp (listAppend' (fst C C) (snd C C))).fst'
  exact short.ite ((optionSome B).comp (bool_not.comp conf)) (const none)

theorem tryQuotient_poly : ComputableInPolyTime tryQuotient Frame Result := by
  let raw := fst Frames O
  let o := snd Frames O
  let input := (map Semantic.demand_poly).comp raw.snd'
  let reduced := project_poly.comp (o.prod input)
  exact binaryAnswer_poly.comp (raw.fst'.prod reduced)

theorem resolve_poly : ComputableInPolyTime resolve CachedCode Result := by
  let query := (fst Frame C).snd'.prod (snd Frame C)
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (checkWithRepair_poly.comp query) MinimalPins.finishRows_poly

theorem finish_poly : ComputableInPolyTime finish Frame Result := by
  let raw := fst Frames O
  let o := snd Frames O
  let input := (map Semantic.demand_poly).comp raw.snd'
  let closed := Saturation.closedCatalog_poly.comp (o.prod input)
  exact resolve_poly.comp (id'.prod closed)

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly tryQuotient_poly finish_poly).comp
    (attach_poly.comp Latent.openFrame_poly)

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) Generated.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange