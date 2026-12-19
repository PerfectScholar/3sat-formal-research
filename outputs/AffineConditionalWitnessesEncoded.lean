import AffineConditionalWitnessesLower
import ResidualScopeMomentBallNative
import ResidualTernaryAffineFanoPrivateStarNative

/-! An executable radius check on sparse, binary-labelled affine equations. -/
namespace BooleanWitnessAlgebra.Conditional.Encoded

open AffinePivotDefect
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary (encodeBit encodeBit_weighted)
open CanonicalResidual.PinSummary.MomentBall (selections selections_exact)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar
  (equationCheck equationCheck_exact)

abbrev Eqn := AffineEquation Nat
abbrev Request := XORSAT.System × Eqn

def frame (q : Request) : List Nat := XORSAT.labels (q.2 :: q.1)

def readSupport (moves : List Nat) : Nat → Bool := moves.contains

def pass (q : Request) (moves : List Nat) : Bool :=
  !(q.1.all (fun g => equationCheck g (readSupport moves))) ||
    equationCheck q.2 (readSupport moves)

def inspect (radius : Nat) (q : Request) : Bool :=
  (selections radius (frame q)).all (pass q)

def checked (cap : Nat) (q : Request) : Option Bool :=
  if q.1.length ≤ cap then some (inspect (cap + 1) q) else none

abbrev Key (ns : List Nat) := (ns.toFinset : Type)

def coord (ns : List Nat) (v : Nat) : Form (Key ns) :=
  if h : v ∈ ns.toFinset then coordinate ⟨v,h⟩ else 0

def liftEquation (ns : List Nat) (e : Eqn) : Form (Key ns) :=
  (e.vars.map (coord ns)).sum - AffineMap.const F₂ _ (encodeBit e.rhs)

def liftSupport (ns : List Nat) (s : Finset (Key ns)) : Nat → Bool :=
  fun v => if h : v ∈ ns.toFinset then decide ((⟨v,h⟩ : Key ns) ∈ s) else false

private theorem bits_equal (x y : Bool) : encodeBit x = encodeBit y ↔ x = y := by
  cases x <;> cases y <;> decide

private theorem coord_at (ns : List Nat) (s : Finset (Key ns)) (v : Nat) :
    coord ns v (bitVector s) = encodeBit (liftSupport ns s v) := by
  by_cases inside : v ∈ ns.toFinset
  · by_cases hit : (⟨v,inside⟩ : Key ns) ∈ s <;>
      simp [coord,liftSupport,inside,hit,coordinate,bitVector,encodeBit]
  · simp [coord,liftSupport,inside,encodeBit]

theorem liftEquation_exact (ns : List Nat) (e : Eqn) (s : Finset (Key ns)) :
    liftEquation ns e (bitVector s) = 0 ↔ e.Holds (liftSupport ns s) := by
  have sum (vs : List Nat) :
      ((vs.map (coord ns)).sum : Form (Key ns)) (bitVector s) =
      (vs.map (fun v => encodeBit (liftSupport ns s v))).sum := by
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      change coord ns v (bitVector s) + ((rest.map (coord ns)).sum : Form (Key ns)) (bitVector s) =
        encodeBit (liftSupport ns s v) + (rest.map (fun u => encodeBit (liftSupport ns s u))).sum
      rw [coord_at,ih]
  have finish := encodeBit_weighted (liftSupport ns s) e.vars
  change encodeBit (List.map (liftSupport ns s) e.vars).sum =
    (e.vars.map (fun v => encodeBit (liftSupport ns s v))).sum at finish
  change ((e.vars.map (coord ns)).sum : Form (Key ns)) (bitVector s) - encodeBit e.rhs = 0 ↔
    (e.vars.map (liftSupport ns s)).sum = e.rhs
  rw [sum,← finish,sub_eq_zero,bits_equal]

private noncomputable def movesOf {ns : List Nat} (s : Finset (Key ns)) : List Nat :=
  s.toList.map Subtype.val

private theorem moves_fit {ns : List Nat} {s : Finset (Key ns)} {r : Nat} (size : s.card ≤ r) :
    movesOf s ∈ selections r ns := by
  refine (selections_exact ..).mpr ⟨by simpa [movesOf] using size,?_⟩
  intro v seen
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
  exact List.mem_toFinset.mp i.property

private theorem moved_read {ns : List Nat} (s : Finset (Key ns)) :
    readSupport (movesOf s) = liftSupport ns s := by
  funext v
  apply Bool.eq_iff_iff.mpr
  by_cases inside : v ∈ ns.toFinset
  · simp only [readSupport,List.contains_iff_mem,liftSupport,dite_eq_left inside,decide_eq_true_eq]
    constructor
    · intro used
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp used
      have same : i = (⟨v,inside⟩ : Key ns) := Subtype.ext eq
      exact same ▸ Finset.mem_toList.mp hi
    · intro kept
      exact List.mem_map.mpr ⟨⟨v,inside⟩,Finset.mem_toList.mpr kept,rfl⟩
  · simp only [readSupport,List.contains_iff_mem,liftSupport,dite_eq_right inside,Bool.false_eq_true,iff_false]
    intro used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact inside i.property

private theorem lift_guards (q : Request) (s : Finset (Key (frame q))) :
    On (q.1.map (liftEquation (frame q))) (bitVector s) ↔ q.1.Holds (liftSupport (frame q) s) := by
  simp only [On,List.forall_mem_map,liftEquation_exact,AffineSystem.Holds]

theorem pass_exact (q : Request) (moves : List Nat) :
    pass q moves = true ↔ q.1.Holds (readSupport moves) → q.2.Holds (readSupport moves) := by
  classical
  have first : (q.1.all (fun g => equationCheck g (readSupport moves))) = true ↔
      q.1.Holds (readSupport moves) := by simp [AffineSystem.Holds,equationCheck_exact]
  simp only [pass,Bool.or_eq_true_iff,Bool.not_eq_true',equationCheck_exact]
  constructor
  · rintro (failed | passed) held
    · exact Bool.noConfusion (failed.symm.trans (first.mpr held))
    · exact passed
  · intro law
    by_cases held : q.1.Holds (readSupport moves)
    · exact .inr (law held)
    · exact .inl (Bool.eq_false_iff.mpr (fun h => held (first.mp h)))

private def supportOf (ns : List Nat) (a : Nat → Bool) : Finset (Key ns) :=
  Finset.univ.filter fun v => a v.val

private theorem read_agrees {ns : List Nat} (a : Nat → Bool) {v : Nat} (seen : v ∈ ns) :
    liftSupport ns (supportOf ns a) v = a v := by
  have tag : v ∈ ns.toFinset := List.mem_toFinset.mpr seen
  simp [liftSupport,tag,supportOf]

private theorem check_holds_congr {e : Eqn} {a b : Nat → Bool}
    (agree : ∀ v ∈ e.vars, a v = b v) : e.Holds a ↔ e.Holds b := by
  have same := List.map_congr_left agree
  simp only [AffineEquation.Holds,same]

private theorem in_frame {q : Request} {e : Eqn} (used : e ∈ q.2 :: q.1) {v : Nat} (seen : v ∈ e.vars) :
    v ∈ frame q := XORSAT.mem_labels.mpr ⟨e,used,seen⟩

theorem inspect_exact {q : Request} {cap : Nat} (bound : q.1.length ≤ cap) :
    inspect (cap + 1) q = true ↔ ∀ a : Nat → Bool, q.1.Holds a → q.2.Holds a := by
  constructor
  · intro checks
    have small : LawOn {s | s.card ≤ cap + 1} (q.1.map (liftEquation (frame q)))
        (liftEquation (frame q) q.2) := by
      intro s size before
      have ok := List.all_eq_true.mp checks (movesOf s) (moves_fit size)
      have law := (pass_exact q (movesOf s)).mp ok
      rw [moved_read] at law
      exact (liftEquation_exact ..).mpr (law ((lift_guards q s).mp before))
    have full := (radius_exact (by simpa using bound) (liftEquation (frame q) q.2)).mp small
    intro a fits
    let s := supportOf (frame q) a
    have guarded : q.1.Holds (liftSupport (frame q) s) := by
      intro e used
      exact (check_holds_congr (fun v seen =>
        read_agrees a (in_frame (List.mem_cons_of_mem _ used) seen))).mpr (fits e used)
    have result := (liftEquation_exact ..).mp (full s (Set.mem_univ _) ((lift_guards q s).mpr guarded))
    exact (check_holds_congr (fun v seen =>
      read_agrees a (in_frame (q := q) List.mem_cons_self seen))).mp result
  · intro full
    exact List.all_eq_true.mpr (fun moves _ => (pass_exact q moves).mpr (full _))

theorem checked_exact {q : Request} {cap : Nat} {value : Bool} (out : checked cap q = some value) :
    q.1.length ≤ cap ∧ (value = true ↔ ∀ a : Nat → Bool, q.1.Holds a → q.2.Holds a) := by
  unfold checked at out
  split at out
  · rename_i bounded
    cases out
    exact ⟨bounded,inspect_exact bounded⟩
  · contradiction

end BooleanWitnessAlgebra.Conditional.Encoded
