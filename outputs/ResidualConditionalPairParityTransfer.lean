import ResidualOppositeBinaryBalanceFeedbackNative

/-! Cache the signed pair frame in each polarity of a pivot. A pair parity
that flips between the two frames gives a ternary parity on the original
formula, even when the ordinary rows use auxiliary variables. -/
namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice slice_exact)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_sound)

set_option maxRecDepth 8300
set_option maxHeartbeats 2400000

abbrev Frames := Equations × Equations

def frames (q : Query × Nat) : Frames :=
  ((Feedback.snapshot (slice q.1 q.2 false)).1,(Feedback.snapshot (slice q.1 q.2 true)).1)

def matched (p : Frames × Target) : Bool :=
  Feedback.known (p.1.1,p.2) && Feedback.known (p.1.2,(p.2.1,!p.2.2))

def ternaryRow (u : Nat) (t : Target) : AffineEquation Nat := ⟨[u,t.1.1,t.1.2],t.2⟩

def candidates (p : CNF Nat × Nat) : List Target :=
  (Feedback.earlier p).flatMap fun v => Feedback.targetsFrom (p.1,v)

def fromAnchor (p : Query × Nat) : Equations :=
  let tables := frames p
  ((candidates (p.1.2,p.2)).filter fun t => matched (tables,t)).map (ternaryRow p.2)

def harvest (q : Query) : Equations := q.2.distinctVars.flatMap fun u => fromAnchor (q,u)

def strengthen (q : Query) : Query := (harvest q ++ q.1,q.2)

def decide (q : Query) : Option Bool :=
  let combined := strengthen q
  if XORSAT.solve combined.1 then Feedback.decide combined else some false

def run (f : CNF Nat) : Option Bool :=
  (Feedback.run f).orElse fun _ => decide ([],f)

theorem matched_sound {q : Query} {u : Nat} {t : Target} {a : Assignment}
    (hit : matched (frames (q,u),t) = true) (model : AffineUnitPropagation.Holds q a) :
    (ternaryRow u t).Holds a := by
  obtain ⟨negative,positive⟩ := Bool.and_eq_true_iff.mp hit
  cases bit : a u with
  | false =>
    have pinned := (slice_exact q u false a).mpr ⟨model,bit⟩
    have inside := (Feedback.snapshot_exact _ a).mpr pinned
    have pair := (Feedback.parityRow_exact a t).mp (Feedback.known_sound negative inside.1)
    simpa [ternaryRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,bit] using pair
  | true =>
    have pinned := (slice_exact q u true a).mpr ⟨model,bit⟩
    have inside := (Feedback.snapshot_exact _ a).mpr pinned
    have pair := (Feedback.parityRow_exact a (t.1,!t.2)).mp (Feedback.known_sound positive inside.1)
    change (a t.1.1 ^^ a t.1.2) = !t.2 at pair
    simp [ternaryRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,bit,pair]

theorem candidates_exact {p : CNF Nat × Nat} {t : Target} :
    t ∈ candidates p ↔ t.1.1 ∈ p.1.distinctVars ∧ t.1.2 ∈ p.1.distinctVars ∧
      p.2 < t.1.1 ∧ t.1.1 < t.1.2 := by
  rcases t with ⟨⟨v,w⟩,rhs⟩
  cases rhs <;> simp [candidates,Feedback.earlier,Feedback.targetsFrom,and_assoc,and_left_comm] <;> tauto

theorem fromAnchor_sound {q : Query} {u : Nat} {a : Assignment}
    (model : AffineUnitPropagation.Holds q a) : (fromAnchor (q,u)).Holds a := by
  intro e inside
  obtain ⟨t,found,rfl⟩ := List.mem_map.mp inside
  exact matched_sound (List.mem_filter.mp found).2 model

theorem harvest_contains {q : Query} {u : Nat} {t : Target}
    (present : u ∈ q.2.distinctVars) (inside : t ∈ candidates (q.2,u))
    (hit : matched (frames (q,u),t) = true) : ternaryRow u t ∈ harvest q :=
  List.mem_flatMap.mpr ⟨u,present,List.mem_map_of_mem (List.mem_filter.mpr ⟨inside,hit⟩)⟩

theorem strengthen_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (strengthen q) a ↔ AffineUnitPropagation.Holds q a := by
  change ((harvest q ++ q.1).Holds a ∧ q.2.eval a = true) ↔ (q.1.Holds a ∧ q.2.eval a = true)
  rw [holds_append]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun model => ⟨⟨?_,model.1⟩,model.2⟩⟩
  intro e used
  obtain ⟨u,_,has⟩ := List.mem_flatMap.mp used
  exact fromAnchor_sound model _ has

theorem decide_of_affine_conflict {q : Query} (bad : ¬ XORSAT.Satisfiable (strengthen q).1) :
    decide q = some false := by
  have no : XORSAT.solve (strengthen q).1 ≠ true := fun h => bad ((XORSAT.solve_eq_true_iff _).mp h)
  simp [decide,no]

theorem decide_exact {q : Query} {b : Bool} (known : decide q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases solved : XORSAT.solve (strengthen q).1 = true
  · have verdict : Feedback.decide (strengthen q) = some b := by simpa [decide,solved] using known
    exact (Feedback.decide_exact verdict).trans (exists_congr (strengthen_exact q))
  · have wrong : false = b := Option.some.inj (by simpa [decide,solved] using known)
    rw [← wrong]
    exact iff_of_false (by decide) (by
      rintro ⟨a,model⟩
      exact solved ((XORSAT.solve_eq_true_iff _).mpr ⟨a,((strengthen_exact q a).mpr model).1⟩))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  apply orElse_sound (fun _ h => Feedback.run_exact h) ?_ hit
  intro t verdict
  refine (decide_exact (q := ([],f)) verdict).trans ?_
  constructor
  · rintro ⟨a,_,model⟩
    exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,by simp [AffineSystem.Holds],model⟩

theorem preserves_previous_answer {f : CNF Nat} {b : Bool} (hit : Feedback.run f = some b) :
    run f = some b := by simp [run,hit]

theorem run_of_new_answer {f : CNF Nat} {b : Bool} (hit : decide ([],f) = some b) :
    run f = some b := by
  cases earlier : Feedback.run f with
  | none => simp [run,earlier,hit]
  | some seen =>
    have known : run f = some seen := preserves_previous_answer earlier
    have definition : b = true ↔ f.Satisfiable := by
      refine (decide_exact hit).trans ⟨?_,?_⟩
      · rintro ⟨a,_,model⟩
        exact ⟨a,model⟩
      · rintro ⟨a,model⟩
        exact ⟨a,by simp [AffineSystem.Holds],model⟩
    have same : seen = b := Bool.eq_iff_iff.mpr ((run_exact known).trans definition.symm)
    exact same ▸ known

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary
