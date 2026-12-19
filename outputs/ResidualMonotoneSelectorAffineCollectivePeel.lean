import ResidualMonotoneSelectorAffineClausePeel
import ResidualAffineUnitPropagation

/-! Factor opposing pivot-row refutations through one conditioned closure per
distinct row on the smaller side. Opposite rows are tested against this
same closure, and no distributed pivot clauses are stored. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open AffineRows (Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

def sides (p : BoundedPivot.Input) : CNF Nat × CNF Nat :=
  let lo := (BoundedPivot.phase p false).dedup
  let hi := (BoundedPivot.phase p true).dedup
  if lo.length ≤ hi.length then (lo,hi) else (hi,lo)

def restrict (c : Closed) (r : Clause Nat) : Closed := (AffineClauseVolume.deny r ++ c.1,c.2)

def conditioned (c : Closed) (r : Clause Nat) : Closed := AffineUnitPropagation.normalize (restrict c r)

def blocked (c : Closed) (s : Clause Nat) : Bool := AffineUnitPropagation.refute (restrict c s)

def through (c : Closed) (other : CNF Nat) (r : Clause Nat) : Bool :=
  let saved := conditioned c r
  other.all (blocked saved)

abbrev ThroughCheck := Closed → CNF Nat → Clause Nat → Bool

def ThroughCheck.Sound (check : ThroughCheck) : Prop :=
  ∀ {c : Closed} {other : CNF Nat} {r : Clause Nat}, check c other r = true →
    ∀ a : Assignment, AffineUnitPropagation.Holds c a → r.eval a = false →
      ∀ s ∈ other, s.eval a = false → False

def factoredBy (check : ThroughCheck) (f : Equations) (p : BoundedPivot.Input) : Bool :=
  let (small,large) := sides p
  small.all (check (f,BoundedPivot.outsideRows p) large)

abbrev factored := factoredBy through

def criterion (f : Equations) (p : BoundedPivot.Input) : Bool :=
  factored f p || safe f p

theorem prefix_count (p : BoundedPivot.Input) :
    (sides p).1.length =
      min (BoundedPivot.phase p false).dedup.length (BoundedPivot.phase p true).dedup.length := by
  unfold sides
  dsimp only
  split
  · exact (Nat.min_eq_left (by assumption)).symm
  · exact (Nat.min_eq_right (Nat.le_of_not_ge (by assumption))).symm

private theorem eval_dedup (f : CNF Nat) (a : Assignment) : CNF.eval a f.dedup = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem sides_exact (p : BoundedPivot.Input) (a : Assignment) :
    (sides p).1.eval a = true ∨ (sides p).2.eval a = true ↔
      (BoundedPivot.phase p false).eval a = true ∨ (BoundedPivot.phase p true).eval a = true := by
  unfold sides
  dsimp only
  split <;> simp only [eval_dedup]
  exact or_comm

theorem restrict_exact (c : Closed) (r : Clause Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (restrict c r) a ↔
      r.eval a = false ∧ AffineUnitPropagation.Holds c a := by
  simp only [restrict,AffineUnitPropagation.Holds,AffineSystem.Holds,List.forall_mem_append,
    ← AffineClauseVolume.deny_exact, and_assoc]

theorem prefix_exact (c : Closed) (r : Clause Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (conditioned c r) a ↔ r.eval a = false ∧ AffineUnitPropagation.Holds c a :=
  (AffineUnitPropagation.normalize_exact (restrict c r) a).trans (restrict_exact c r a)

theorem pair_exact (c : Closed) (r s : Clause Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (restrict (conditioned c r) s) a ↔
      s.eval a = false ∧ r.eval a = false ∧ AffineUnitPropagation.Holds c a := by
  rw [restrict_exact,prefix_exact]

theorem blocked_sound {c : Closed} {r s : Clause Nat} (hit : blocked (conditioned c r) s = true) :
    ∀ a : Assignment, AffineUnitPropagation.Holds c a → r.eval a = false → s.eval a = false → False :=
  fun a h hr hs => AffineUnitPropagation.refute_sound hit ⟨a,(pair_exact ..).mpr ⟨hs,hr,h⟩⟩

theorem blocked_complete_of_consumed {c : Closed} {r s : Clause Nat}
    (done : (AffineUnitPropagation.normalize (restrict (conditioned c r) s)).2 = []) :
    blocked (conditioned c r) s = true ↔
      ∀ a : Assignment, AffineUnitPropagation.Holds c a → r.eval a = false → s.eval a = false → False := by
  refine ⟨blocked_sound,?_⟩
  intro disjoint
  apply AffineUnitPropagation.refute_complete_of_empty done
  rintro ⟨a,h⟩
  obtain ⟨hs,hr,original⟩ := (pair_exact ..).mp h
  exact disjoint a original hr hs

private theorem failed_row {g : CNF Nat} {a : Assignment} (bad : g.eval a ≠ true) :
    ∃ r ∈ g, r.eval a = false := by
  by_contra! no
  apply bad
  exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => Bool.eq_true_of_ne_false (no r hr))

theorem factoredBy_sound {check : ThroughCheck} (verified : check.Sound) :
    Criterion.Sound (factoredBy check) := by
  intro f p a hit board outside
  let c : Closed := (f,BoundedPivot.outsideRows p)
  have casesGood : (sides p).1.eval a = true ∨ (sides p).2.eval a = true := by
    by_contra! no
    obtain ⟨r,hr,mr⟩ := failed_row no.1
    obtain ⟨s,hs,ms⟩ := failed_row no.2
    change (sides p).1.all (check c (sides p).2) = true at hit
    have first := List.all_eq_true.mp hit r hr
    exact verified first a ⟨board,outside⟩ mr s hs ms
  have phases := (sides_exact p a).mp casesGood
  have joined := (PairProjection.disjoin_eval ..).mpr phases
  have summary : (BoundedPivot.summary p).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    obtain ⟨raw,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp joined raw used)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr hl,truth⟩
  exact (BoundedPivot.output_exact p a).mp (by
    simpa only [BoundedPivot.output,CNF.eval_append,Bool.and_eq_true] using And.intro outside summary)

theorem through_sound : ThroughCheck.Sound through := by
  intro c other r hit a model hr s used hs
  exact blocked_sound (List.all_eq_true.mp hit s used) a model hr hs

theorem factored_sound : Criterion.Sound factored := factoredBy_sound through_sound

theorem criterion_sound : Criterion.Sound criterion := by
  intro f p a hit board outside
  simp only [criterion,Bool.or_eq_true] at hit
  exact hit.elim (fun h => factored_sound h board outside) (fun h => (erase_exact h board).mp outside)

theorem criterion_retains {f : Equations} {p : BoundedPivot.Input} (h : safe f p = true) :
    criterion f p = true := by simp [criterion,h]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

