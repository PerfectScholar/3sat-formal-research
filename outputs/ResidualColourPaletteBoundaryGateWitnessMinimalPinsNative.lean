import ResidualColourPaletteBoundaryGateWitnessMinimalPinsSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows build_poly)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev D := encRows
private abbrev OC := encPair O C
private abbrev OR := encPair O R
private abbrev Cover := encPair C R
private abbrev TrialCode := encPair Cover L
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev Frames := encPair C Zs
private abbrev Frame := encPair Frames O
private abbrev CachedCode := encPair Frame C
private abbrev PreparedCode := encPair C (encPair O C)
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

theorem hit_poly : ComputableInPolyTime hit (encPair R R) B := by
  let q := fst (encPair R R) L
  let check := (contains_poly L).comp (q.fst'.prod (snd (encPair R R) L))
  exact anyWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains l) (snd R R) check

theorem covers_poly : ComputableInPolyTime covers Cover B := by
  let q := fst Cover R
  exact allWithInput (test := fun (p : CNF Nat × Clause Nat) r => hit (p.2,r)) (fst C R)
    (hit_poly.comp (q.snd'.prod (snd Cover R)))

private theorem erase_poly :
    ComputableInPolyTime (fun q : Trial => removeLiteral (q.1.2,q.2)) TrialCode R :=
  Generated.removeLiteral_poly.comp ((fst Cover L).snd'.prod (snd Cover L))

theorem trim_poly : ComputableInPolyTime trim TrialCode R := by
  let q := fst TrialCode R
  let released := snd TrialCode R
  have choose := (covers_poly.comp (q.fst'.fst'.prod released)).ite released q.fst'.snd'
  exact choose.comp (id'.prod erase_poly)

theorem pick_poly : ComputableInPolyTime pick C R := by
  have initial := (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)
  have scan := (foldlWith_spec (step := fun rs keep l => trim ((rs,keep),l))
    (fst C R) (snd C R) (snd C R) trim_poly
    (fun p _ keep => keep.Sublist p.2)
    (fun _ => List.Sublist.refl _) (fun _ _ _ _ _ h => (trim_sublist _).trans h)
    (snd C R).polyBounded_length (fun _ _ _ _ sub => length_encList_sublist L sub)).1
  exact scan.comp (id'.prod initial)

theorem privateRow_poly : ComputableInPolyTime privateRow TrialCode (encOption R) := by
  let saved := encPair TrialCode R
  let q := fst saved R
  have body := hit_poly.comp (q.snd'.prod (snd saved R))
  have scan := findWithInput
    (test := fun (p : Trial × Clause Nat) r => !hit (p.2,r))
    (fst TrialCode R).fst'.fst' (bool_not.comp body)
  exact scan.comp (id'.prod erase_poly)

theorem clashes_poly : ComputableInPolyTime clashes OR B := by
  let arg := encPair OR L
  let q := fst arg L
  have edge := Generated.conflict_poly.comp (q.fst'.fst'.prod (q.snd'.prod (snd arg L)))
  have inner := anyWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) m =>
    conflict (p.1.1,p.2,m)) (fst OR L).snd' edge
  exact anyWithInput (test := fun (p : Oracle × Clause Nat) l => p.2.any fun m => conflict (p.1,l,m))
    (snd O R) inner

attribute [local irreducible] clashes pick

theorem check_poly : ComputableInPolyTime check OC Result := by
  let rows := snd O C
  let empty := (contains_poly R).comp (rows.prod (const []))
  let bad := clashes_poly.comp ((fst O C).prod (pick_poly.comp rows))
  exact empty.ite (const (some false)) (bad.ite (const none) (const (some true)))

theorem evaluate_poly : ComputableInPolyTime evaluate OC Result :=
  check_poly.comp ((fst O C).prod Saturation.closedCatalog_poly)

theorem cache_poly : ComputableInPolyTime cache Frames CachedCode := by
  let p := fst Frames O
  let o := snd Frames O
  let original := (map Semantic.demand_poly).comp p.snd'
  have save := Saturation.closedCatalog_poly.comp (o.prod original)
  exact (id'.prod save).comp (id'.prod (build_poly.comp (fst C Zs)))

theorem checkRows_poly : ComputableInPolyTime checkRows CachedCode Result :=
  check_poly.comp ((fst Frame C).snd'.prod (snd Frame C))

private theorem index_poly : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs := by
  have row : ComputableInPolyTime (id (α := Row)) (encPair R encUnary) Z :=
    ((fst R encUnary).prod (unary_to_binary.comp (snd R encUnary))).of_enc_eq (fun _ => rfl)
  exact ((map row).comp (zipIdx R)).of_enc_eq (fun _ => by simp)

theorem finishRows_poly : ComputableInPolyTime finishRows CachedCode Result := by
  let frame := fst Frame C
  let o := frame.snd'
  let active := Latent.active_poly.comp (o.prod frame.fst'.snd')
  let extended := index_poly.comp (snd Frame C)
  let chosen := (map (fst R N)).comp (Latent.reduce_poly.comp (o.prod (extended.prod active)))
  have bound : ComputableInPolyTime
      (fun p : Cached => (p.1.1.1,p.1.2,(Latent.reduce (p.1.2,p.2.zipIdx,
        Latent.active (p.1.2,p.1.1.2))).map Prod.fst)) CachedCode PreparedCode :=
    frame.fst'.fst'.prod (o.prod chosen)
  exact Semantic.solveWith_poly.comp bound

theorem probe_poly : ComputableInPolyTime probe ScopeCode Result :=
  checkRows_poly.comp (cache_poly.comp Latent.openFrame_poly)

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly checkRows_poly finishRows_poly).comp
    (cache_poly.comp Latent.openFrame_poly)

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) Generated.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins