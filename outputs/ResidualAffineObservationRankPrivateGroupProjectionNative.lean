import ResidualAffineObservationRankPrivateGroupProjectionGate
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn)
open AffineClauseVolume (Query Satisfiable)
open AffineClauseVolume.BoundedOverlap (Pair pairs_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev P := encPair R R
private abbrev Fmt := encPair G K
private abbrev Source := encPair Fmt C
private abbrev Ob := encPair G (encList G)
private abbrev Mark := encOption E
private abbrev Marks := encList Mark
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev Verdict := encOption B

theorem hidden_poly :
    ComputableInPolyTime (fun p : Equations × List Nat => hidden p.1 p.2) Fmt K := by
  let ctx := fst Fmt N
  let name := snd Fmt N
  exact filterWithInput (test := fun (p : Equations × List Nat) v => !(p.2.contains v))
    (AffineRows.labels_poly.comp (fst G K)) (bool_not.comp (contains ctx.snd' name))

theorem image_poly :
    ComputableInPolyTime (fun p : Equations × List Nat => image p.1 p.2) Fmt G :=
  AffineRows.project_poly.comp ((fst G K).prod hidden_poly)

attribute [local irreducible] image in
theorem obstruction_poly :
    ComputableInPolyTime (fun p : (Equations × List Nat) × CNF Nat => obstruction p.1.1 p.1.2 p.2)
      Source Ob := by
  let all := fst Fmt C
  let clauses := snd Fmt C
  let ctx := fst Source R
  let chosen := snd Source R
  let combine := listAppend' (AffineClauseVolume.deny_poly.comp chosen) ctx.fst'.fst'
  let proj := image_poly.comp (combine.prod ctx.fst'.snd')
  let single := mapWithInput
    (f := fun (p : (Equations × List Nat) × CNF Nat) r => image (AffineClauseVolume.deny r ++ p.1.1) p.1.2)
    clauses proj
  let joined := listAppend' ((flatten E).comp single) (image_poly.comp all)
  let ctx₂ := fst Source P
  let chosen₂ := snd Source P
  let both := listAppend' chosen₂.fst' chosen₂.snd'
  let inter := listAppend' (AffineClauseVolume.deny_poly.comp both) ctx₂.fst'.fst'
  let placed := image_poly.comp (inter.prod ctx₂.fst'.snd')
  let mapped := mapWithInput
    (f := fun (p : (Equations × List Nat) × CNF Nat) (rs : Pair) =>
      image (AffineClauseVolume.deny (rs.1 ++ rs.2) ++ p.1.1) p.1.2)
    (pairs_poly.comp clauses) placed
  apply (joined.prod mapped).of_enc_eq
  intro p
  simp only [obstruction,Function.comp_apply,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
  rfl

private theorem negateRow_poly : ComputableInPolyTime AffineWidthTwo.negate E E := by
  have names : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop
  have bit : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop
  exact encAffineEquation_mk_polyTime N names (bool_not.comp bit)

attribute [local irreducible] XORSAT.solve AffineFrameRankOne.one in
theorem negatePiece_poly :
    ComputableInPolyTime (fun p : Equations × Equations => negatePiece p.1 p.2) (encPair G G) Mark := by
  let live := XORSAT.computableInPolyTime_solve.comp (listAppend' (snd G G) (fst G G))
  let toggled := optionMapWithInput (f := fun (_ : Equations × Equations) e => AffineWidthTwo.negate e)
    AffineFrameRankOne.one_poly (negateRow_poly.comp (snd (encPair G G) E))
  exact live.ite toggled (const (some (⟨[],false⟩ : Eqn)))

attribute [local irreducible] negatePiece in
theorem tags_poly : ComputableInPolyTime tags Ob Marks := by
  let read := fst Ob G
  let piece := snd Ob G
  exact mapWithInput (f := fun (p : Problem) O => negatePiece p.1 O)
    (snd G (encList G)) (negatePiece_poly.comp (read.fst'.prod piece))

theorem rebuild_poly : ComputableInPolyTime rebuild Marks G :=
  map (optionGetDWithInput (id' (encIn := Mark)) (const (⟨[],false⟩ : Eqn)))

attribute [local irreducible] rebuild in
theorem conclude_poly :
    ComputableInPolyTime (fun p : Problem × List (Option Eqn) => conclude p.1 p.2) (encPair Ob Marks) Verdict := by
  let data := fst Ob Marks
  let ms := snd Ob Marks
  have someRows := allWithInput (test := fun (_ : Problem × List (Option Eqn)) r => r.isSome)
    ms (optionIsSome (snd (encPair Ob Marks) Mark))
  let board := listAppend' (rebuild_poly.comp ms) data.fst'
  let run := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp board)
  exact someRows.ite run (const none)

attribute [local irreducible] conclude tags XORSAT.solve in
theorem decideBlock_poly : ComputableInPolyTime decideBlock Ob Verdict := by
  let ready := XORSAT.computableInPolyTime_solve.comp (fst G (encList G))
  exact ready.ite (conclude_poly.comp (id'.prod tags_poly)) (const (some false))

attribute [local irreducible] obstruction decideBlock PrivateGroupMass.bill PrivateGroupMass.directions in
theorem matching_poly (width : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => matching width p.1 p.2) QG B := by
  let q := fst Q C
  let g := snd Q C
  let reduced := PrivateGroupMass.remainder_poly.comp (q.snd'.prod g)
  let exterior := (CNF.computableInPolyTime_distinctVars N).comp reduced
  let input := q.fst'.prod exterior
  let homogeneous := PrivateGroupMass.directions_poly.comp input
  let mass := (PrivateGroupMass.bill_poly width).comp (homogeneous.prod g)
  let tight := beq mass (const (2^width))
  let result := decideBlock_poly.comp (obstruction_poly.comp (input.prod g))
  exact bool_and' tight (beq result (const (some false)))

attribute [local irreducible] matching in
theorem eligible_poly (width : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => eligible width p.1 p.2) QG B := by
  have widths := allWithInput (test := fun (_ : Query × CNF Nat) r => decide (r.length ≤ width))
    (snd Q C) (unary_le' ((length_list L).comp (snd QG R)) (const (encOut := U) width))
  exact bool_and' widths (matching_poly width)

def offer (width : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible width q g then some (PrivateGroupMass.dropGroup q g) else none

def step (width cap : Nat) (q : Query) : Query :=
  let unique := q.2.dedup
  ((offer width q unique).orElse fun _ =>
    (SharedCoverMass.packets cap unique).findSome? (offer width q)).getD q

theorem step_eq (width cap : Nat) (q : Query) :
    step width cap q = ((PrivateGroupMass.candidates cap q.2).findSome? (offer width q)).getD q := by
  simp only [step,PrivateGroupMass.candidates,List.findSome?_cons]
  cases h : offer width q q.2.dedup <;> rfl

private theorem offer_sound {width : Nat} {q t : Query} {g : CNF Nat}
    (hit : offer width q g = some t) : eligible width q g = true ∧ t = PrivateGroupMass.dropGroup q g := by
  by_cases yes : eligible width q g = true
  · have same : PrivateGroupMass.dropGroup q g = t := by simpa [offer,yes] using hit
    exact ⟨yes,same.symm⟩
  · simp [offer,yes] at hit

theorem step_exact (width cap : Nat) (q : Query) : Satisfiable (step width cap q) ↔ Satisfiable q := by
  cases hit : (PrivateGroupMass.candidates cap q.2).findSome? (offer width q) with
  | none => simp [step_eq,hit]
  | some t =>
    obtain ⟨g,_,found⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨good,rfl⟩ := offer_sound found
    simpa [step_eq,hit] using eligible_exact good

theorem step_shape (width cap : Nat) (q : Query) :
    (step width cap q).1 = q.1 ∧ (step width cap q).2.Sublist q.2 := by
  cases hit : (PrivateGroupMass.candidates cap q.2).findSome? (offer width q) with
  | none => simp [step_eq,hit,List.Sublist.refl]
  | some t =>
    obtain ⟨g,_,found⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨_,rfl⟩ := offer_sound found
    simpa only [step_eq,hit,Option.getD_some] using (show
      (PrivateGroupMass.dropGroup q g).1 = q.1 ∧ (PrivateGroupMass.dropGroup q g).2.Sublist q.2 from
      ⟨rfl,List.filter_sublist⟩)

def close (width cap : Nat) (q : Query) : Query := (step width cap)^[q.2.length] q

theorem iterate_shape (width cap : Nat) (q : Query) (i : Nat) :
    ((step width cap)^[i] q).1 = q.1 ∧ ((step width cap)^[i] q).2.Sublist q.2 := by
  induction i with
  | zero => exact ⟨rfl,List.Sublist.refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have shape := step_shape width cap ((step width cap)^[i] q)
    exact ⟨shape.1.trans ih.1,shape.2.trans ih.2⟩

theorem close_exact (width cap : Nat) (q : Query) : Satisfiable (close width cap q) ↔ Satisfiable q := by
  have kept (i : Nat) : Satisfiable ((step width cap)^[i] q) ↔ Satisfiable q := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact kept _

attribute [local irreducible] eligible PrivateGroupMass.remainder in
theorem offer_poly (width : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => offer width p.1 p.2) QG (encOption Q) := by
  let q := fst Q C
  let g := snd Q C
  let smaller := q.fst'.prod (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact (eligible_poly width).ite ((optionSome Q).comp smaller) (const none)

attribute [local irreducible] offer SharedCoverMass.packets in
theorem step_poly (width cap : Nat) : ComputableInPolyTime (step width cap) Q Q := by
  let unique := (AutarkyProfile.dedup_poly R).comp (snd G C)
  let first := (offer_poly width).comp ((id' (encIn := Q)).prod unique)
  have later := findSome_poly ((SharedCoverMass.packets_poly cap).comp unique) (offer_poly width)
  let chosen := optionElimWithInput (body := fun (_ : Query) got => some got) first later
    ((optionSome Q).comp (snd Q Q))
  apply (optionGetDWithInput chosen id').of_enc_eq
  intro q
  cases h : offer width q q.2.dedup <;> simp [step,h]

attribute [local irreducible] step in
theorem close_poly (width cap : Nat) : ComputableInPolyTime (close width cap) Q Q := by
  let fuel := (length_list R).comp (snd G C)
  refine iterateWith (par := id) (step := fun (_ : Query) => step width cap) id' fuel id'
    ((step_poly width cap).comp (snd Q Q)) PolyBounded.self ?_
  intro q i _
  have shape := iterate_shape width cap q i
  have bits := length_encList_sublist R shape.2
  show (Q ((step width cap)^[i] q)).length ≤ (Q q).length
  simp only [length_encPair,shape.1]
  exact Nat.add_le_add_left bits _

def prepare (groupCap : Nat) (q : Query) : Query := close 3 groupCap (PrivateGroupOverlap.prepare groupCap q)

theorem prepare_exact (groupCap : Nat) (q : Query) : Satisfiable (prepare groupCap q) ↔ Satisfiable q :=
  (close_exact 3 groupCap (PrivateGroupOverlap.prepare groupCap q)).trans
    (PrivateGroupOverlap.prepare_exact groupCap q)

theorem prepare_poly (groupCap : Nat) : ComputableInPolyTime (prepare groupCap) Q Q :=
  (close_poly 3 groupCap).comp (PrivateGroupOverlap.prepare_poly groupCap)

def solve (groupCap k cap : Nat) (q : Query) : Option Bool :=
  (Absorbed.finish k cap (prepare groupCap q)).orElse fun _ => PrivateGroupOverlap.solve groupCap k cap q

theorem solve_exact {groupCap k cap : Nat} {q : Query} {b : Bool}
    (hit : solve groupCap k cap q = some b) : b = true ↔ Satisfiable q := by
  cases first : Absorbed.finish k cap (prepare groupCap q) with
  | none => exact PrivateGroupOverlap.solve_exact (by simpa [solve,first] using hit)
  | some a =>
    have eq : a = b := by simpa [solve,first] using hit
    subst b
    exact (Absorbed.finish_exact first).trans (prepare_exact groupCap q)

theorem solve_retains {groupCap k cap : Nat} {q : Query} {b : Bool}
    (old : PrivateGroupOverlap.solve groupCap k cap q = some b) : solve groupCap k cap q = some b := by
  cases first : Absorbed.finish k cap (prepare groupCap q) with
  | none => simp [solve,first,old]
  | some a =>
    have equal := Bool.eq_iff_iff.mpr
      (((Absorbed.finish_exact first).trans (prepare_exact groupCap q)).trans
        (PrivateGroupOverlap.solve_exact old).symm)
    simp [solve,first,equal]

theorem solve_of_cleared {groupCap k cap : Nat} {q : Query}
    (empty : (prepare groupCap q).2 = []) (sat : Satisfiable q) :
    solve groupCap k cap q = some true := by
  obtain ⟨a,ha,_⟩ := (prepare_exact groupCap q).mpr sat
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩
  simp [solve,Absorbed.finish,empty,yes]

attribute [local irreducible] Absorbed.finish PrivateGroupOverlap.solve prepare in
theorem solve_poly (groupCap k cap : Nat) : ComputableInPolyTime (solve groupCap k cap) Q Verdict := by
  let first := (Absorbed.finish_poly k cap).comp (prepare_poly groupCap)
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) first
    (PrivateGroupOverlap.solve_poly groupCap k cap) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases h : Absorbed.finish k cap (prepare groupCap q) <;> simp [solve,h]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin

attribute [local irreducible] ComputableInPolyTime

def solve (groupCap k cap : Nat) (f : CNF Nat) : Option Bool :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.solve groupCap k cap (SharedStack.query f)

theorem solve_exact {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solve groupCap k cap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.solve_exact hit).trans
    (SharedStack.query_exact f)

theorem solve_retains {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : PrivateGroupOverlap.solve groupCap k cap f = some b) : solve groupCap k cap f = some b :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.solve_retains old

attribute [local irreducible] AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.solve SharedStack.query in
theorem solve_poly (groupCap k cap : Nat) :
    ComputableInPolyTime (solve groupCap k cap) encCNF (encOption encBool) := by
  unfold solve
  exact (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.solve_poly groupCap k cap).comp
    SharedStack.query_poly

theorem P_eq_NP_of_positive_coverage {groupCap k cap : Nat}
    (covers : ∀ f ∈ ThreeSAT, solve groupCap k cap f = some true) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  let decision := fun f => (solve groupCap k cap f).getD false
  have time : ComputableInPolyTime decision encCNF encBool :=
    optionGetDWithInput (solve_poly groupCap k cap) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decision time _ enc
  intro f
  constructor
  · intro yes
    cases found : solve groupCap k cap f with
    | none => simp [decision,found] at yes
    | some b => exact (solve_exact found).mp (by simpa [decision,found] using yes)
  · intro positive
    simp [decision,covers f positive]

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupProjection

