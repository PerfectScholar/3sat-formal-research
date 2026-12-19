import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionConflictKernel
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev K := BatchBinary.encRow
private abbrev Ks := encList K
private abbrev F := encCNF
private abbrev O := encPinOracle
private abbrev M := encPair L L
private abbrev P := encPair (encPair K L) (encPair M M)
private abbrev Ps := encList P
private abbrev E := encPair K K
private abbrev G := encList E
private abbrev D := encPair O Ps
private abbrev Pos := encPair O (encPair F F)
private abbrev Core := encPair Ks (encPair U G)
private abbrev Out := encOption Ks

private theorem target_poly : ComputableInPolyTime target P K :=
  (fst (encPair K L) (encPair M M)).fst'

attribute [local irreducible] Reachable.together target in
theorem conflicts_poly :
    ComputableInPolyTime (fun p : PinOracle × List Plan => conflicts p.1 p.2) D G := by
  let Q := encPair D P
  let q := fst Q P
  let r := snd Q P
  let test := bool_not.comp (Reachable.together_poly.comp ((q.fst'.fst'.prod q.snd').prod r))
  let choices := filterWithInput (test := fun (p : (PinOracle × List Plan) × Plan) r =>
    !Reachable.together p.1.1 p.2 r) (fst D P).snd' test
  let edge := (target_poly.comp q.snd').prod (target_poly.comp r)
  let row := mapWithInput (f := fun (p : (PinOracle × List Plan) × Plan) r =>
    (target p.2,target r)) choices edge
  let raw := flatMapWithInput (f := fun (p : PinOracle × List Plan) q =>
    (p.2.filter fun r => !Reachable.together p.1 q r).map fun r => (target q,target r)) (snd O Ps) row
  exact (AutarkyProfile.dedup_poly E).comp raw

private theorem live_poly : ComputableInPolyTime live G Ks := by
  let row := cons' (fst K K) (cons' (snd K K) (const ([] : List Key)))
  exact (AutarkyProfile.dedup_poly K).comp
    (flatMapWithInput (f := fun (_ : Edges) (e : Edge) => [e.1,e.2]) id' (row.comp (snd G E)))

private theorem neighbors_poly :
    ComputableInPolyTime (fun p : Edges × Key => neighbors p.1 p.2) (encPair G K) Ks := by
  let p := fst (encPair G K) E
  let e := snd (encPair G K) E
  let old := fst G K
  let left := filterWithInput (test := fun (p : Edges × Key) e => e.1 == p.2)
    old (beq e.fst' p.snd')
  let right := filterWithInput (test := fun (p : Edges × Key) e => e.2 == p.2)
    old (beq e.snd' p.snd')
  exact (AutarkyProfile.dedup_poly K).comp
    (listAppend' ((map (snd K K)).comp left) ((map (fst K K)).comp right))

attribute [local irreducible] neighbors in
theorem forced_poly (k : Nat) : ComputableInPolyTime (forced k) G Ks := by
  let prepare := neighbors_poly.prod (snd G K)
  let near := fst Ks K
  let vertex := snd Ks K
  let loops := contains near vertex
  let high := unary_lt' (const (encOut := U) k) ((length_list K).comp near)
  let test := (bool_or' loops high).comp prepare
  exact filterWithInput (test := fun (es : Edges) v =>
    let ns := neighbors es v
    ns.contains v || decide (k < ns.length)) live_poly test

private theorem uncovered_poly :
    ComputableInPolyTime (fun p : Edges × List Key => uncovered p.1 p.2) (encPair G Ks) G := by
  let p := fst (encPair G Ks) E
  let e := snd (encPair G Ks) E
  let first := bool_not.comp (contains p.snd' e.fst')
  let second := bool_not.comp (contains p.snd' e.snd')
  exact filterWithInput (test := fun (p : Edges × List Key) (e : Edge) =>
    (!p.2.contains e.1) && (!p.2.contains e.2)) (fst G Ks) (bool_and' first second)

attribute [local irreducible] forced live uncovered in
theorem compress_poly (k : Nat) : ComputableInPolyTime (compress k) G (encOption Core) := by
  let ready := (id'.prod (forced_poly k))
  let yes := snd G Ks
  let rest := uncovered_poly.comp (id' (encIn := encPair G Ks))
  let size := (length_list K).comp yes
  let left := unary_sub' (const (encOut := U) k) size
  let small := unary_mul' left (const (encOut := U) (k+1))
  let actual := (length_list K).comp (live_poly.comp rest)
  let gate := bool_and' (unary_le' size (const (encOut := U) k)) (unary_le' actual small)
  let out := yes.prod (left.prod rest)
  let run := gate.ite ((optionSome Core).comp out) (const none)
  exact (run.comp ready).of_enc_eq (fun es => by simp [compress,Bool.and_eq_true])

attribute [local irreducible] uncovered in
theorem cover_search_poly (k : Nat) : ComputableInPolyTime (coverSearch k) G Out := by
  let empty := beq (length_list E) (const (encOut := U) 0)
  induction k with
  | zero =>
    exact (empty.ite (const (some ([] : List Key))) (const none)).of_enc_eq
      (fun es => by cases es <;> rfl)
  | succ k ih =>
    let head := listHeadDWithInput (id' (encIn := G)) (const (encOut := E) ([],[]))
    let left := head.fst'
    let right := head.snd'
    let isolated (f : Edges → Key) (fTime : ComputableInPolyTime f G K) :
        ComputableInPolyTime (fun es => coverSearch k (uncovered es [f es])) G Out :=
      ih.comp (uncovered_poly.comp (id'.prod (cons' fTime (const []))))
    let compete (f : Edges → Key) (fTime : ComputableInPolyTime f G K) :
        ComputableInPolyTime (fun es => (coverSearch k (uncovered es [f es])).map (f es :: ·)) G Out :=
      optionMapWithInput (f := fun es keys => f es :: keys) (isolated f fTime)
        (cons' (fTime.comp (fst G Ks)) (snd G Ks))
    let keep := (optionSome Ks).comp (snd G Ks)
    have run := optionElimWithInput (body := fun (_ : Edges) v => some v)
      (compete _ left) (compete _ right) keep
    refine (empty.ite (const (some ([] : List Key))) run).of_enc_eq (fun es => ?_)
    cases es with
    | nil => rfl
    | cons edge es =>
      change (encOption Ks) (coverSearch (k+1) (edge :: es)) =
        (encOption Ks) (((coverSearch k (uncovered (edge :: es) [edge.1])).map (edge.1 :: ·)).elim
          ((coverSearch k (uncovered (edge :: es) [edge.2])).map (edge.2 :: ·)) (fun v => some v))
      simp only [coverSearch]
      cases coverSearch k (uncovered (edge :: es) [edge.1]) <;> rfl

attribute [local irreducible] coverSearch in
private theorem run_at_poly (k : Nat) :
    ComputableInPolyTime (fun p : Nat × Edges => runAt k p.1 p.2) (encPair U G) Out := by
  let ask := fst U G
  let graph := snd U G
  induction k with
  | zero =>
    let zero := beq ask (const (encOut := U) 0)
    exact (zero.ite ((cover_search_poly 0).comp graph) (const none)).of_enc_eq
      (fun p => by simp [runAt,beq_iff_eq])
  | succ k ih =>
    let matchFuel := beq ask (const (encOut := U) (k+1))
    exact (matchFuel.ite ((cover_search_poly (k+1)).comp graph) ih).of_enc_eq
      (fun p => by simp [runAt,beq_iff_eq])

attribute [local irreducible] compress runAt in
theorem bounded_cover_poly (k : Nat) : ComputableInPolyTime (boundedCover k) G Out := by
  let engine := (run_at_poly k).comp (snd Ks (encPair U G))
  let pack := fst Core Ks
  let xs := snd Core Ks
  let join := listAppend' pack.fst' xs
  let finish := optionMapWithInput (f := fun (p : List Key × (Nat × Edges)) rest => p.1 ++ rest)
    engine join
  let run := optionElimWithInput
    (body := fun (_ : Edges) (p : List Key × (Nat × Edges)) =>
      (runAt k p.2.1 p.2.2).map (fun rest => p.1 ++ rest))
    (compress_poly k) (const (encOut := Out) none) (finish.comp (snd G Core))
  exact run.of_enc_eq (fun es => by
    unfold boundedCover
    cases compress k es <;> rfl)

private theorem survivors_poly :
    ComputableInPolyTime (fun p : List Plan × List Key => survivorsOf p.1 p.2) (encPair Ps Ks) Ps := by
  let p := fst (encPair Ps Ks) P
  let q := snd (encPair Ps Ks) P
  exact filterWithInput (test := fun (p : List Plan × List Key) q => !p.2.contains (target q))
    (fst Ps Ks) (bool_not.comp (contains p.snd' (target_poly.comp q)))

attribute [local irreducible] boundedCover conflicts survivorsOf in
theorem select_poly (k : Nat) :
    ComputableInPolyTime (fun p : PinOracle × List Plan => select k p.1 p.2) D (encOption Ps) := by
  let scan := (bounded_cover_poly k).comp conflicts_poly
  let transform := survivors_poly.comp ((fst D Ks).snd'.prod (snd D Ks))
  exact optionMapWithInput (f := fun (p : PinOracle × List Plan) selected => survivorsOf p.2 selected)
    scan transform

private theorem remaining_poly :
    ComputableInPolyTime (fun p : Clause Nat × Lit => remaining p.1 p.2) (encPair K L) K := by
  let p := fst (encPair K L) L
  let l := snd (encPair K L) L
  exact filterWithInput (test := fun (p : Clause Nat × Lit) l => l != p.2)
    (fst K L) (bool_not.comp (beq l p.snd'))

attribute [local irreducible] remaining in
private theorem clauses_poly : ComputableInPolyTime clauses Ps F :=
  map (remaining_poly.comp (fst (encPair K L) (encPair M M)))

attribute [local irreducible] select Cached.prepare Cached.plans clauses in
theorem rescue_poly (k : Nat) :
    ComputableInPolyTime (fun p : PinOracle × CNF Nat => rescue k p.1 p.2) (encPair O F) (encOption F) := by
  let init := (fst O F).prod (Cached.plans_poly.comp Cached.prepare_poly)
  let choice := (select_poly k).comp init
  exact optionMapWithInput (f := fun (_ : PinOracle × CNF Nat) qs => clauses qs)
    choice (clauses_poly.comp (snd (encPair O F) Ps))

attribute [local irreducible] OneOmission.projectRows rescue in
theorem project_rows_poly (k : Nat) :
    ComputableInPolyTime (fun p : PinOracle × CNF Nat => projectRows k p.1 p.2) (encPair O F) (encOption F) := by
  let keep := (optionSome F).comp (snd (encPair O F) F)
  exact (optionElimWithInput (body := fun (_ : PinOracle × CNF Nat) r => some r)
    OneOmission.project_rows_poly (rescue_poly k) keep).of_enc_eq
    (fun p => by unfold projectRows; cases OneOmission.projectRows p.1 p.2 <;> rfl)

#print axioms conflicts_poly
#print axioms forced_poly
#print axioms compress_poly
#print axioms cover_search_poly
#print axioms bounded_cover_poly
#print axioms select_poly
#print axioms rescue_poly
#print axioms project_rows_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel
