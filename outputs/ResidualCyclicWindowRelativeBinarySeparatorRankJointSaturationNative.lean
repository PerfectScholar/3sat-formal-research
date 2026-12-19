import ResidualCyclicWindowRelativeBinarySeparatorRankJointSaturation

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.JointSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (bits)
open BinaryTorsoPath.TwoCut (Pins valueAt)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open AffineFrameConsequences (hull hull_poly)
open PairContraction (Group PairQuery)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair
  (deny orderedPairs ordered_mem ordered_pairs_poly)
local notation "emitDeny" => Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.emit
local notation "emitDeny_poly" => Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.emit_poly

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1950000
set_option maxRecDepth 14500

private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev OP := encPair O O
private abbrev P := encPair OP OP
private abbrev E := encPair N N
private abbrev Q := encPair S E
private abbrev D := encPair Ns P
private abbrev Ds := encList D
private abbrev PairCode := encPair E Ds
private abbrev One := encPair N (encList (encPair Ns (encPair B B)))
private abbrev H := encPair S S
private abbrev T := encPair B S
private abbrev U := encPair S T

attribute [local irreducible] PairContraction.selected in
private theorem offer_poly (cap : Nat) : ComputableInPolyTime (offer cap) Q (encOption PairCode) := by
  let gs := PairContraction.selected_poly cap
  exact ((listIsEmpty' D).comp gs).ite (const none) ((optionSome PairCode).comp ((snd S E).prod gs))

attribute [local irreducible] offer Saturation.eligible in
theorem pairPick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × State => pairPick cap p.1 p.2) H (encOption PairCode) := by
  let pairs := ordered_pairs_poly.comp Saturation.eligible_poly
  let f := (offer_poly cap).comp ((fst H E).snd'.prod (snd H E))
  let find := findWithInput (test := fun (q : State × State) p => (offer cap (q.2,p)).isSome)
    pairs (optionIsSome f)
  have search := optionElimWithInput (body := fun (q : State × State) p => offer cap (q.2,p)) find (const none) f
  apply search.of_enc_eq
  intro q
  change (encOption PairCode) ((orderedPairs (Saturation.eligible q.1 q.2)).findSome?
      (fun p => offer cap (q.2,p))) =
    (encOption PairCode) (((orderedPairs (Saturation.eligible q.1 q.2)).find?
      (fun p => (offer cap (q.2,p)).isSome)).elim none (fun p => offer cap (q.2,p)))
  rw [← CanonicalResidual.BinaryTorsoPath.TwoCut.Early.find_bind]
  cases ((orderedPairs (Saturation.eligible q.1 q.2)).find? (fun p => (offer cap (q.2,p)).isSome)) <;> rfl

attribute [local irreducible] Saturation.pick pairPick SeparatorRank.replace PairContraction.replace in
theorem next_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × State => next cap p.1 p.2) H (encOption S) := by
  let pairData := snd H PairCode
  let pairModel := PairContraction.replace_poly.comp
    (((fst H PairCode).snd'.prod pairData.fst').prod pairData.snd')
  let binary := optionElimWithInput (body := fun (s : State × State) (p : PairChoice) =>
    some (PairContraction.replace ((s.2,p.1),p.2)))
    (pairPick_poly cap) (const none) ((optionSome S).comp pairModel)
  let unaryData := snd H One
  let unaryModel := SeparatorRank.replace_poly.comp
    (((fst H One).snd'.prod unaryData.fst').prod unaryData.snd')
  have machine := optionElimWithInput (body := fun (s : State × State) (p : Saturation.Choice) =>
    some (SeparatorRank.replace ((s.2,p.1),p.2)))
    (Saturation.pick_poly cap) binary ((optionSome S).comp unaryModel)
  apply machine.of_enc_eq
  rintro ⟨start,cur⟩
  unfold next
  cases h : Saturation.pick cap start cur with
  | none => cases k : pairPick cap start cur <;> simp_all
  | some p => simp

attribute [local irreducible] next in
private theorem tick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Saturation.Snapshot => tick cap p.1 p.2) U T := by
  let status := snd S T
  let choose := (next_poly cap).comp ((fst S T).prod status.snd')
  let stopped := (const true (encOut := B)).prod status.snd'
  let changed := (const false (encOut := B)).prod (snd U S)
  let update := optionElimWithInput (body := fun (_ : State × Saturation.Snapshot) t => (false,t))
    choose stopped changed
  exact status.fst'.ite status update

private def allRows (p : Pins) : CNF Nat :=
  emitDeny p ((some false,some false),(some false,some false))

private def pairBudget (start : State) : CNF Nat :=
  (orderedPairs (candidates start)).flatMap allRows

private theorem pairBudget_poly : ComputableInPolyTime pairBudget S F := by
  let words : ComputableInPolyTime allRows E F :=
    (emitDeny_poly).comp (id'.prod (const (encOut := P) ((some false,some false),(some false,some false))))
  exact flatMapWithInput (f := fun (_ : State) p => allRows p) (ordered_pairs_poly.comp candidates_poly)
    (words.comp (snd S E))

private theorem message_sublist {start : State} {p : Pins}
    (used : p ∈ orderedPairs (candidates start)) (gs : List Group) :
    (PairContraction.message p gs).Sublist (pairBudget start) := by
  have localFit : (PairContraction.message p gs).Sublist (allRows p) := by
    change ((bits.filter fun b => valueAt b (PairContraction.combined gs) == some false).map (deny p)).Sublist
      (bits.map (deny p))
    exact List.filter_sublist.map _
  have inBudget (xs : List Pins) (atP : p ∈ xs) : (allRows p).Sublist (xs.flatMap allRows) := by
    induction xs with
    | nil => contradiction
    | cons x rest ih =>
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp atP with rfl | hit
      · exact List.sublist_append_left _ _
      · exact (ih hit).trans (List.sublist_append_right _ _)
  exact localFit.trans (inBudget _ used)

private theorem pair_growth {start cur : State} {p : Pins}
    (used : p ∈ orderedPairs (candidates start)) (gs : List Group) :
    (S (PairContraction.replace ((cur,p),gs))).length ≤ (S cur).length + (F (pairBudget start)).length := by
  let xs := PairContraction.message p gs
  let ys := TwoTerminal.outsideRows cur.2 (PairContraction.erased gs)
  let es := restAffine cur (PairContraction.erased gs)
  have pre : (F xs).length ≤ (F (pairBudget start)).length :=
    length_encList_sublist R (message_sublist used gs)
  have rest : (F ys).length ≤ (F cur.2).length := length_encList_sublist R List.filter_sublist
  have aff : (G es).length ≤ (G cur.1).length :=
    length_encList_sublist AffineRows.encEqn List.filter_sublist
  have append : (F (xs ++ ys)).length = (F xs).length + (F ys).length := by
    change (encList R (xs ++ ys)).length =
      (encList R xs).length + (encList R ys).length
    rw [encList_append,List.length_append]
  change (S (es,xs ++ ys)).length ≤ _
  rw [length_encPair,length_encPair]
  change 2 * (G es).length + 1 + (F (xs ++ ys)).length ≤
    2 * (G cur.1).length + 1 + (F cur.2).length + (F (pairBudget start)).length
  rw [append]
  omega

def growth (start : State) : Nat := (F (budgetRows start)).length + (F (pairBudget start)).length

theorem next_growth {cap : Nat} {start cur t : State} (found : next cap start cur = some t) :
    (S t).length ≤ (S cur).length + growth start := by
  rcases next_spec found with ⟨p,h,rfl⟩ | ⟨p,h,rfl⟩
  · obtain ⟨used,eq,_⟩ := Saturation.pick_spec h
    rw [eq]
    change (S (SeparatorRank.contract cap (cur,p.1))).length ≤ _
    have bound : (S (SeparatorRank.contract cap (cur,p.1))).length ≤ (S cur).length + (F (budgetRows start)).length :=
      contract_growth (Saturation.mem_eligible.mp used).1 cap
    exact bound.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  · obtain ⟨used,_,_⟩ := pair_pick_spec h
    obtain ⟨hx,hy,lt⟩ := ordered_mem.mp used
    have initial : p.1 ∈ orderedPairs (candidates start) :=
      ordered_mem.mpr ⟨(Saturation.mem_eligible.mp hx).1,(Saturation.mem_eligible.mp hy).1,lt⟩
    exact (pair_growth initial p.2).trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)

theorem growth_bound : PolyBounded (fun s : State => (S s).length) growth :=
  budgetRows_poly.polyBounded_length.add pairBudget_poly.polyBounded_length

private theorem tick_growth (cap : Nat) (start : State) (status : Saturation.Snapshot) :
    (T (tick cap start status)).length ≤ (T status).length + growth start := by
  rcases status with ⟨done,cur⟩
  cases done with
  | true => exact Nat.le_add_right _ _
  | false =>
    cases h : next cap start cur with
    | none =>
      have eq : tick cap start (false,cur) = (true,cur) := by simp [tick,h]
      rw [eq]
      simp [T,encBool_apply]
    | some t =>
      have eq : tick cap start (false,cur) = (false,t) := by simp [tick,h]
      rw [eq]
      have le := next_growth h
      simp only [T,S,length_encPair,encBool_apply,List.length_singleton] at le ⊢
      omega

attribute [local irreducible] tick candidates in
theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) S S := by
  let initial := (const false (encOut := B)).prod (id' (encIn := S))
  let advance := (tick_poly cap).comp (fst U N)
  have space : PolyBounded (fun s : State => (S s).length) growth :=
    growth_bound
  have loop := foldlWith_of_bounded_growth (step := fun start status (_ : Nat) => tick cap start status)
    (id' (encIn := S)) candidates_poly initial advance space (fun start status _ _ => tick_growth cap start status)
  exact loop.snd'

def solveFixed (cap : Nat) (s : State) : Option Bool :=
  let t := run cap s
  ComponentRank.solveParts cap t (hull t.2)

theorem solveFixed_exact {cap : Nat} {s : State} {b : Bool} (width : Small s.2)
    (out : solveFixed cap s = some b) : b = true ↔ Satisfiable s := by
  let t := run cap s
  change ComponentRank.solveParts cap t (hull t.2) = some b at out
  have narrow : Small t.2 := run_width (cap := cap) width
  have exactness := ComponentRank.solveParts_exact (fun _ => AffineFrameConsequences.hull_holds narrow) out
  exact exactness.trans (run_sat cap s)

attribute [local irreducible] run ComponentRank.solveParts hull in
private theorem solveFixed_poly (cap : Nat) : ComputableInPolyTime (solveFixed cap) S O :=
  ((ComponentRank.solveParts_poly cap).comp (id'.prod (hull_poly.comp (snd G F)))).comp (run_poly cap)

def decideResidual (cap : Nat) (s : State) : Option Bool :=
  let u := Saturation.run cap s
  ((ComponentRank.solveParts cap u (hull u.2)).orElse (fun _ => PairContraction.tryPairs cap u)).orElse
    (fun _ => solveFixed cap u)

theorem decideResidual_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : decideResidual cap s = some b) : b = true ↔ Satisfiable s := by
  let u := Saturation.run cap s
  have width : Small u.2 := Saturation.run_width (cap := cap) small
  change (PairContraction.decideResidual cap s).orElse (fun _ => solveFixed cap u) = some b at out
  exact orElse_sound (fun _ => PairContraction.decideResidual_exact small)
    (fun _ hit => (solveFixed_exact (s := u) width hit).trans (Saturation.run_sat cap s)) out

theorem decideResidual_retains {cap : Nat} {s : State} {b : Bool}
    (old : PairContraction.decideResidual cap s = some b) : decideResidual cap s = some b := by
  change (PairContraction.decideResidual cap s).orElse (fun _ => solveFixed cap (Saturation.run cap s)) = some b
  rw [old]
  rfl

attribute [local irreducible] Saturation.run ComponentRank.solveParts PairContraction.tryPairs solveFixed hull in
theorem decideResidual_poly (cap : Nat) : ComputableInPolyTime (decideResidual cap) S O := by
  let check := (ComponentRank.solveParts_poly cap).comp ((id' (encIn := S)).prod (hull_poly.comp (snd G F)))
  let once := orElse_poly check (PairContraction.tryPairs_poly cap)
  exact (orElse_poly once (solveFixed_poly cap)).comp (Saturation.run_poly cap)

def readClosed (cap : Nat) (s : State) : Option Bool :=
  let facts := hull s.2
  (SeparatorRank.decideGiven cap s facts).orElse (fun _ => decideResidual cap (ComponentRank.enriched s facts))

private theorem readClosed_exact {cap : Nat} {s : State} {b : Bool}
    (small : Small s.2) (scope : ∀ e ∈ s.1,e.vars ⊆ s.2.vars)
    (out : readClosed cap s = some b) : b = true ↔ Satisfiable s := by
  let facts := hull s.2
  let t := ComponentRank.enriched s facts
  change (SeparatorRank.decideGiven cap s facts).orElse (fun _ => decideResidual cap t) = some b at out
  have enrich : Satisfiable t ↔ Satisfiable s :=
    ComponentRank.enriched_sat (fun _ => AffineFrameConsequences.hull_holds small)
  exact orElse_sound (fun _ => SeparatorRank.decideGiven_exact small scope)
    (fun _ h => (decideResidual_exact (s := t) small h).trans enrich) out

attribute [local irreducible] SeparatorRank.decideGiven decideResidual hull in
private theorem readClosed_poly (cap : Nat) : ComputableInPolyTime (readClosed cap) S O := by
  let state := fst S G
  let facts := snd S G
  have enriched : ComputableInPolyTime (fun p : State × XORSAT.System => ComponentRank.enriched p.1 p.2)
      (encPair S G) S := by
    change ComputableInPolyTime (fun p : State × XORSAT.System => (p.1.1 ++ p.2,p.1.2)) (encPair S G) S
    exact (listAppend' state.fst' facts).prod state.snd'
  exact (orElse_poly (SeparatorRank.decideGiven_poly cap) ((decideResidual_poly cap).comp enriched)).comp
    (id'.prod (hull_poly.comp (snd G F)))

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then readClosed cap (FrameClosure.closedState s) else none

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solveMixed at out
  split at out
  · rename_i on
    have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp on r hr)
    exact (readClosed_exact (FrameClosure.closedState_width width)
      (FrameClosure.closedState_scope s) out).trans (FrameClosure.closedState_sat width)
  · contradiction

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : PairContraction.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold PairContraction.solveMixed at old
  split at old
  · rename_i enabled
    unfold solveMixed
    rw [ite_eq_left enabled]
    let closed := FrameClosure.closedState s
    let facts := hull closed.2
    let t := ComponentRank.enriched closed facts
    let oldResult := SeparatorRank.decideGiven cap closed facts
    change oldResult.orElse (fun _ => PairContraction.decideResidual cap t) = some b at old
    change oldResult.orElse (fun _ => decideResidual cap t) = some b
    cases h : oldResult with
    | none =>
      rw [h] at old
      exact decideResidual_retains old
    | some result =>
      rw [h] at old
      exact old
  · contradiction

attribute [local irreducible] readClosed FrameClosure.closedState in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((readClosed_poly cap).comp FrameClosure.closedState_poly) (const none)

#print axioms run_poly
#print axioms solveFixed_exact
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.JointSaturation
