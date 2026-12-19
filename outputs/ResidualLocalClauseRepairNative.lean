import ResidualLocalClauseRepair

namespace CanonicalResidual.LocalClauseRepair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build encOracle)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open Std.Sat (Literal)

set_option maxRecDepth 6300
set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev W := encList N
private abbrev P := encList C
private abbrev O := encOracle
private abbrev J := encPair C R
private abbrev S := encPair (encPair O R) P
private abbrev V := encOption B

theorem negations_poly : ComputableInPolyTime negations R R := by
  let lit := (fst N B).prod (bool_not.comp (snd N B))
  exact map lit

theorem scope_poly : ComputableInPolyTime scope R W := map (fst N B)

attribute [local irreducible] scope in
theorem nearby_poly : ComputableInPolyTime nearby J C :=
  TwoTerminal.localRows_poly.comp ((fst C R).prod (scope_poly.comp (snd C R)))

attribute [local irreducible] scope in
theorem exteriorBinary_poly : ComputableInPolyTime exteriorBinary J C := by
  let outside := TwoTerminal.outsideRows_poly.comp ((fst C R).prod (scope_poly.comp (snd C R)))
  exact filterWithInput (test := fun (_ : Job) (r : Clause Nat) => decide (r.length ≤ 2))
    outside (unary_le' ((length_list L).comp (snd J R)) (const 2))

attribute [local irreducible] nearby negations exteriorBinary in
theorem badPhase_poly : ComputableInPolyTime badPhase J C :=
  listAppend' (SemanticSupport.FloodClosure.restrictList_poly.comp
    (nearby_poly.prod (negations_poly.comp (snd C R)))) exteriorBinary_poly

attribute [local irreducible] scope in
theorem phases_poly : ComputableInPolyTime phases R C := by
  let ctx := fst (encPair R R) L
  let lit := snd (encPair R R) L
  let inside := anyWithInput (test := fun (x : Clause Nat × Clause Nat) l => x.2.contains l)
    (fst R R) (contains ctx.snd' lit)
  exact filterWithInput (test := fun (r p : Clause Nat) => r.any (fun l => p.contains l))
    (Probe.SupportClosure.LinearSeeds.assignments_poly.comp scope_poly) inside

attribute [local irreducible] nearby phases in
theorem repairProfiles_poly : ComputableInPolyTime repairProfiles J P := by
  let lists := phases_poly.comp (snd C R)
  let caseTime := SemanticSupport.FloodClosure.restrictList_poly.comp
    ((nearby_poly.comp (fst J R)).prod (snd J R))
  exact (AutarkyProfile.dedup_poly C).comp (mapWithInput (f := fun q p => (nearby q).restrictList p) lists caseTime)

attribute [local irreducible] ProjectedPins.Shared.check negations in
theorem blocks_poly (n : Nat) : ComputableInPolyTime
    (fun x : (Oracle × Clause Nat) × Profiles => blocks x.1.1 n x.2 x.1.2) S B := by
  induction n with
  | zero =>
    exact bool_and' ((listIsEmpty' C).comp (snd (encPair O R) P))
      (GuardedPrivateEnvelope.pins_poly.comp (fst (encPair O R) P))
  | succ n tailTime =>
    let profiles := snd (encPair O R) P
    let ctx := fst S R
    let chosen := snd S R
    let combined := (AutarkyProfile.dedup_poly L).comp
      (listAppend' ctx.fst'.snd' (negations_poly.comp chosen))
    let pending := ctx.fst'.fst'.prod combined
    let test := GuardedPrivateEnvelope.pins_poly.comp pending
    let rest := (tail (encA := C)).comp ctx.snd'
    let next := tailTime.comp (pending.prod rest)
    let head := (headD (encA := C) (encL := P) []).comp profiles
    let offer := anyWithInput
      (test := fun (x : (Oracle × Clause Nat) × Profiles) r =>
        let more := (x.1.2 ++ negations r).dedup
        ProjectedPins.Shared.check x.1.1 more && blocks x.1.1 n x.2.tail more)
      head (bool_and' test next)
    let old := GuardedPrivateEnvelope.pins_poly.comp (fst (encPair O R) P)
    exact (((listIsEmpty' C).comp profiles).ite old offer).of_enc_eq
      (fun x => by cases h : x.2 <;> simp [blocks,h])

attribute [local irreducible] blocks badPhase repairProfiles in
theorem misses_poly : ComputableInPolyTime misses J B := by
  let oracle := GuardImplicationTable.build_poly.comp badPhase_poly
  exact (blocks_poly 8).comp ((oracle.prod (const (encOut := R) [])).prod repairProfiles_poly)

theorem accepts_poly : ComputableInPolyTime accepts J B := by
  let shape := OneSAT.computableInPolyTime_exactClauseCheck.comp (snd C R)
  let short := allWithInput (test := fun (_ : Job) (r : Clause Nat) => decide (r.length ≤ 3))
    (fst C R) (unary_le' ((length_list L).comp (snd J R)) (const 3))
  exact (bool_and' (bool_and' shape short) ((bool_not.comp misses_poly).of_enc_eq (fun _ => rfl))).of_enc_eq
    (fun _ => rfl)

theorem without_poly : ComputableInPolyTime (fun q : Job => without q.1 q.2) J C := by
  let eq := beq (snd J R) (fst J R).snd'
  have different : ComputableInPolyTime (fun x : Job × Clause Nat => x.2 != x.1.2) (encPair J R) B :=
    (bool_not.comp eq).of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (x : Job) r => r != x.2) (fst C R) different

attribute [local irreducible] accepts without in
theorem pick_poly : ComputableInPolyTime pick C (encOption R) := by
  let input := without_poly.prod (snd C R)
  exact findWithInput (test := fun (f : CNF Nat) r => accepts (without f r,r)) id' (accepts_poly.comp input)

attribute [local irreducible] pick without in
theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := without) pick_poly id' without_poly

attribute [local irreducible] step in
theorem saturate_poly : ComputableInPolyTime saturate C C := by
  let pass := step_poly.comp (snd C C)
  exact iterateWith (par := fun f : CNF Nat => f) (step := fun _ => step)
    id' (length_list R) id' pass (PolyBounded.self)
    (fun f n _ => length_encList_sublist R (iteration_sublist f n))

open PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn
  (runOrPair runOrPair_exact runOrPair_extends runOrPair_poly)

def run (f : CNF Nat) : Option Bool :=
  (runOrPair f).orElse (fun _ => runOrPair (saturate f))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases first : runOrPair f with
  | none =>
    have new : runOrPair (saturate f) = some b := by simpa [run,first] using hit
    exact (runOrPair_exact new).trans (saturate_exact f)
  | some earlier => exact runOrPair_exact (first.trans (by simpa [run,first] using hit))

theorem run_extends {f : CNF Nat} {b : Bool} (old : runOrPair f = some b) : run f = some b := by
  simp [run,old]

attribute [local irreducible] runOrPair saturate in
theorem run_poly : ComputableInPolyTime run C V := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) runOrPair_poly
    (runOrPair_poly.comp saturate_poly) ((optionSome B).comp (snd C B))
  exact result.of_enc_eq (fun f => by cases h : runOrPair f <;> simp [run,h])

end CanonicalResidual.LocalClauseRepair
