import ResidualAffinePhaseMaskGramAlternationGuardedEnvelopeNative

/-! Give one and two pinned variables the same local affine normalization.
Join the four affine boards, including any inconsistent cells, and feed
their strongest joint affine consequences back before the remaining stream. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1250000

def prepare (q : Query) : Query :=
  RankOneClosure.close (Implication.strengthen q)

def relax (q : Query) : Query :=
  prepare (MinimumClause.normalize (prepare q))

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (RankOneClosure.close_exact _ a).trans (Implication.strengthen_exact _ a)

theorem relax_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (relax q) a ↔ AffineUnitPropagation.Holds q a :=
  (prepare_exact _ a).trans ((MinimumClause.normalize_exact _ a).trans (prepare_exact _ a))

def one (q : Query) (v : Nat) (b : Bool) : Equations :=
  (relax (slice q v b)).1

def single (q : Query) (v : Nat) : Equations :=
  Envelope.join (pair (one q v false) (one q v true))

def cell (q : Query) (u v : Nat) (a b : Bool) : Equations :=
  (relax (slice (slice q u a) v b)).1

theorem cell_model {q : Query} {u v : Nat} {bu bv : Bool} {a : Assignment}
    (model : AffineUnitPropagation.Holds q a) (left : a u = bu) (right : a v = bv) :
    (cell q u v bu bv).Holds a := by
  have step := (slice_exact q u bu a).mpr ⟨model,left⟩
  exact ((relax_exact _ a).mpr ((slice_exact _ v bv a).mpr ⟨step,right⟩)).1

def four (F G H K : Equations) : Table := pair F G ++ pair H K

theorem four_support (F G H K : Equations) (a : Assignment) :
    value a (four F G H K) ≠ 0 ↔ F.Holds a ∨ G.Holds a ∨ H.Holds a ∨ K.Holds a := by
  classical
  by_cases f : F.Holds a <;> by_cases g : G.Holds a <;> by_cases h : H.Holds a <;> by_cases k : K.Holds a <;>
    simp [four,pair,value,indicator,f,g,h,k]

def atPair (q : Query) (u v : Nat) : Equations :=
  Envelope.join (four (cell q u v false false) (cell q u v false true)
    (cell q u v true false) (cell q u v true true))

theorem atPair_model {q : Query} (u v : Nat) {a : Assignment} (model : AffineUnitPropagation.Holds q a) :
    (atPair q u v).Holds a := by
  apply Envelope.join_contains
  apply (four_support ..).mpr
  cases hu : a u <;> cases hv : a v
  · exact Or.inl (cell_model model hu hv)
  · exact Or.inr (Or.inl (cell_model model hu hv))
  · exact Or.inr (Or.inr (Or.inl (cell_model model hu hv)))
  · exact Or.inr (Or.inr (Or.inr (cell_model model hu hv)))

theorem atPair_strongest (q : Query) (u v : Nat) (F : Equations) :
    Nested F (atPair q u v) ↔ ∀ x y : Bool, Nested F (cell q u v x y) := by
  refine ⟨fun entail x y a on => ?_,fun every => ?_⟩
  · apply entail a
    apply Envelope.join_contains
    apply (four_support ..).mpr
    cases x <;> cases y
    · exact Or.inl on
    · exact Or.inr (Or.inl on)
    · exact Or.inr (Or.inr (Or.inl on))
    · exact Or.inr (Or.inr (Or.inr on))
  · apply Envelope.join_least
    intro a nz
    rcases (four_support ..).mp nz with ff | ft | tf | tt
    · exact every false false a ff
    · exact every false true a ft
    · exact every true false a tf
    · exact every true true a tt

def partners (q : Query) (u : Nat) : List Nat :=
  q.2.distinctVars.filter (· != u)

def forFirst (q : Query) (u : Nat) : Equations :=
  (partners q u).flatMap (atPair q u)

def harvest (q : Query) : Equations :=
  q.2.distinctVars.flatMap (forFirst q)

def boost (q : Query) : Query :=
  (Envelope.compressFrame (harvest q ++ q.1),q.2)

theorem boost_inherits (q : Query) : Nested q.1 (boost q).1 :=
  fun _ h => ((holds_append ..).mp ((Envelope.compressFrame_exact ..).mp h)).2

theorem boost_keeps_pair {q : Query} {u v : Nat} (first : u ∈ q.2.distinctVars)
    (second : v ∈ q.2.distinctVars) (different : v ≠ u) : Nested (atPair q u v) (boost q).1 := by
  intro a board e he
  have harvested := ((holds_append ..).mp ((Envelope.compressFrame_exact ..).mp board)).1
  have part : v ∈ partners q u := List.mem_filter.mpr ⟨second,by simp [different]⟩
  exact harvested e (List.mem_flatMap.mpr ⟨u,first,List.mem_flatMap.mpr ⟨v,part,he⟩⟩)

theorem boost_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (boost q) a ↔ AffineUnitPropagation.Holds q a := by
  refine ⟨fun on => ⟨boost_inherits q a on.1,on.2⟩,fun model => ⟨?_,model.2⟩⟩
  apply (Envelope.compressFrame_exact ..).mpr
  refine (holds_append ..).mpr ⟨?_,model.1⟩
  intro e used
  obtain ⟨u,_,byU⟩ := List.mem_flatMap.mp used
  obtain ⟨v,_,byV⟩ := List.mem_flatMap.mp byU
  exact atPair_model u v model e byV

theorem boost_prefixes {q : Query} (ready : PrefixRepresentable q) :
    PrefixRepresentable (boost q) :=
  Closure.filtered_inherits (keep := fun _ => true) (by simp [boost,List.filter_true])
    (boost_inherits q) (fun _ _ _ _ impossible => by simp at impossible) ready

def decide (q : Query) : Option Bool :=
  let lifted := boost q
  if XORSAT.solve lifted.1 then Envelope.decide lifted else some false

theorem decide_exact {q : Query} {b : Bool} (hit : decide q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases live : XORSAT.solve (boost q).1 = true
  · have prior : Envelope.decide (boost q) = some b := by simpa [decide,live] using hit
    exact (Envelope.decide_exact prior).trans (exists_congr (boost_exact q))
  · have negative : b = false := by simpa [decide,live,eq_comm] using hit
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,model⟩
    exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,((boost_exact q a).mpr model).1⟩)

theorem decide_rejects_pair {q : Query} {u v : Nat}
    (first : u ∈ q.2.distinctVars) (second : v ∈ q.2.distinctVars) (different : v ≠ u)
    (dead : ¬ XORSAT.Satisfiable (atPair q u v)) : decide q = some false := by
  have no : XORSAT.solve (boost q).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨a,on⟩ := (XORSAT.solve_eq_true_iff _).mp ok
    exact dead ⟨a,boost_keeps_pair first second different a on⟩
  simp [decide,no]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope
