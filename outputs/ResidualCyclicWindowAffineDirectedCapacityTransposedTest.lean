import ResidualCyclicWindowAffineDirectedCapacityTransposedNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Equations)

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def unitRequests (g : Equations) : Equations :=
  (XORSAT.labels g).flatMap fun v => AffineWidthTwo.alternatives [v]

def positions (g : Equations) : Bool × Equations :=
  let questions := unitRequests g
  let result := AffineSharedElimination.run (g,questions)
  (result.1,AffineClauseBatch.selected (questions,result.2))

theorem position_mem {g : Equations} {e : Eqn} :
    e ∈ (positions g).2 ↔ e ∈ unitRequests g ∧ ∀ a,g.Holds a → e.Holds a := by
  let requests := unitRequests g
  constructor
  · intro used
    obtain ⟨⟨r,b⟩,listed,same⟩ := List.mem_map.mp used
    obtain ⟨slot,ok⟩ := List.mem_filter.mp listed
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp slot
    obtain ⟨left,right⟩ := List.getElem?_zip_eq_some.mp atI
    change r = e at same
    change b = true at ok
    subst r b
    obtain ⟨p,equal,forces⟩ := (AffineSharedElimination.run_replies (g,requests) i).mp right
    have eq := Option.some.inj (left.symm.trans equal)
    subst p
    exact ⟨List.mem_of_getElem? left,forces⟩
  · rintro ⟨used,forces⟩
    obtain ⟨i,left⟩ := List.mem_iff_getElem?.mp used
    have right := (AffineSharedElimination.run_replies (g,requests) i).mpr ⟨e,left,forces⟩
    exact List.mem_map.mpr ⟨(e,true),List.mem_filter.mpr
      ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨left,right⟩),rfl⟩,rfl⟩

theorem positions_sound {g : Equations} {a : Nat → Bool} (h : g.Holds a) :
    ((positions g).2).Holds a :=
  fun _ e => (position_mem.mp e).2 a h

theorem positions_narrow (g : Equations) : AffineWidthTwo.Narrow (positions g).2 := by
  intro e he
  obtain ⟨v,_,used⟩ := List.mem_flatMap.mp (position_mem.mp he).1
  simp only [AffineWidthTwo.alternatives,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> (change 1 ≤ 2; decide)

def test (s : State) : Bool × CNF Nat :=
  let out := positions (enrich s).1
  (out.1,s.2 ++ AffineWidthTwo.asCNF out.2)

def refutes (s : State) : Bool :=
  let p := test s
  !p.1 || (GuardImplicationTable.build p.2).1

theorem refutes_sound {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (hit : refutes s = true) :
    ¬ Satisfiable s := by
  rintro ⟨a,affine,binary⟩
  have board := (enrich_exact thin).mpr ⟨affine,binary⟩
  have live : (test s).1 = true :=
    (AffineSharedElimination.run_live _).mpr ⟨a,board.1⟩
  have keeps : (AffineWidthTwo.asCNF (positions (enrich s).1).2).eval a = true :=
    (AffineWidthTwo.asCNF_exact (positions_narrow _) _).mpr (positions_sound board.1)
  have model : (test s).2.eval a = true := by
    change (s.2 ++ AffineWidthTwo.asCNF (positions (enrich s).1).2).eval a = true
    simp only [CNF.eval_append,binary,keeps,Bool.and_self]
  have narrow : ∀ r ∈ (test s).2,r.length ≤ 2 := by
    intro r used
    rcases List.mem_append.mp used with old | fresh
    · exact thin r old
    · exact AffineWidthTwo.asCNF_width _ r fresh
  have noConflict : (GuardImplicationTable.build (test s).2).1 = false := by
    apply Bool.eq_false_of_not_eq_true
    intro bad
    exact ((GuardImplicationTable.conflict_exact narrow).mp bad) ⟨a,model⟩
  exact Bool.false_ne_true (by simpa only [refutes,live,noConflict,Bool.not_true,Bool.or_self] using hit)

def decideOn (s : State) : Option Bool :=
  if (s.2.all AffineBinaryAbsorption.binary && refutes s) = true then some false else none

theorem decide_on_exact {s : State} {b : Bool} (hit : decideOn s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases flag : (s.2.all AffineBinaryAbsorption.binary && refutes s) = true
  · obtain ⟨thin,answer⟩ := Bool.and_eq_true_iff.mp flag
    have eq : b = false := (Option.some.inj (by simpa [decideOn,flag] using hit)).symm
    subst b
    exact iff_of_false Bool.false_ne_true
      (refutes_sound (fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)) answer)
  · simp [decideOn,flag] at hit

def decideDenied (s : State) (r : Clause Nat) : Option Bool := decideOn (CapacityBranch.condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool} (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  (decide_on_exact hit).trans (CapacityBranch.condition_exact s r)

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev Out := encOption B
private abbrev Report := encPair B G

private theorem unit_requests_poly : ComputableInPolyTime unitRequests G G := by
  let names := AffineRows.labels_poly
  let q := cons' (snd G N) (const [])
  exact flatMapWithInput (f := fun (_ : Equations) v => AffineWidthTwo.alternatives [v])
    names (AffineWidthTwo.alternatives_poly.comp q)

attribute [local irreducible] unitRequests AffineSharedElimination.run in
theorem positions_poly : ComputableInPolyTime positions G Report := by
  let Replies := encPair B (encList B)
  let P := encPair G Replies
  let ans := snd G Replies
  let keep : ComputableInPolyTime AffineClauseBatch.selected (encPair G (encList B)) G :=
    (map (fst E B)).comp ((filter (snd E B)).comp (ComputableInPolyTime.zip E B))
  let sent := id'.prod unit_requests_poly
  let together : ComputableInPolyTime (fun g => (unitRequests g,AffineSharedElimination.run (g,unitRequests g))) G P :=
    unit_requests_poly.prod (AffineSharedElimination.run_poly.comp sent)
  exact (ans.fst'.prod (keep.comp ((fst G Replies).prod ans.snd'))).comp together

attribute [local irreducible] positions enrich AffineWidthTwo.asCNF in
private theorem test_poly : ComputableInPolyTime test S (encPair B F) := by
  let p := fst S Report
  let out := snd S Report
  let col := listAppend' p.snd' (Cofactor.AffineHorn.asCNF_poly.comp out.snd')
  exact (out.fst'.prod col).comp (id'.prod (positions_poly.comp enrich_poly.fst'))

attribute [local irreducible] test in
theorem refutes_poly : ComputableInPolyTime refutes S B := by
  let yes := fst B F
  let conflicting := (GuardImplicationTable.build_poly.comp (snd B F)).fst'
  exact (bool_or' (bool_not.comp yes) conflicting).comp test_poly

attribute [local irreducible] refutes in
theorem decide_on_poly : ComputableInPolyTime decideOn S Out :=
  (bool_and' ((computableInPolyTime_all_length_le 2).comp (snd G F)) refutes_poly).ite
    (const (some false)) (const none)

attribute [local irreducible] decideOn CapacityBranch.condition in
theorem decide_denied_poly : ComputableInPolyTime (fun p : State × Clause Nat => decideDenied p.1 p.2)
    (encPair S R) Out := decide_on_poly.comp CapacityBranch.condition_poly

#print axioms position_mem
#print axioms refutes_sound
#print axioms decide_denied_exact
#print axioms positions_poly
#print axioms decide_denied_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed
