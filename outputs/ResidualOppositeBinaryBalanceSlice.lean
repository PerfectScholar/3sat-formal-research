import ResidualOppositeBinaryBalance

namespace CanonicalResidual.OppositeBinaryBalance

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice slice_exact)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 7000
set_option maxHeartbeats 1750000

def endpointsOf (r : Clause Nat) : Edge :=
  ((r[0]?.getD (0,false)).1,(r[1]?.getD (0,false)).1)

def read (s : Bool) (r : Clause Nat) : Edges :=
  let e := endpointsOf r
  if r == row s e then [e] else []

def collect (f : CNF Nat) : Bank := (f.flatMap (read true),f.flatMap (read false))

def learn (f : CNF Nat) : Equations := parity (close (collect f))

def keepUncovered (p : CNF Nat × CNF Nat) : CNF Nat :=
  p.1.filter fun r => !p.2.contains r

def replace (p : Query × Bank) : Query :=
  (parity p.2 ++ p.1.1,keepUncovered (p.1.2,clauses p.2))

def augment (q : Query) : Query := replace (q,close (collect q.2))

def pairSlice (q : Query) (uv : Nat × Nat) (a b : Bool) : Query :=
  augment (slice (slice q uv.1 a) uv.2 b)

def settle (q : Query) : Query :=
  RankOneClosure.close (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close q)))

def phaseImpossible (q : Query) (uv : Nat × Nat) (a b : Bool) : Bool :=
  !XORSAT.solve (settle (pairSlice q uv a b)).1

theorem read_exact {s : Bool} {r : Clause Nat} {e : Edge} :
    e ∈ read s r ↔ row s e = r := by
  constructor
  · intro found
    unfold read at found
    dsimp only at found
    split at found
    · rename_i yes
      have eq := List.mem_singleton.mp found
      rw [eq]
      exact (beq_iff_eq.mp yes).symm
    · exact (List.not_mem_nil found).elim
  · rintro rfl
    have recovery : endpointsOf (row s e) = e := by cases e; rfl
    simp [read,recovery]

theorem collect_exact {f : CNF Nat} {e : Edge} :
    (e ∈ (collect f).1 ↔ row true e ∈ f) ∧ (e ∈ (collect f).2 ↔ row false e ∈ f) := by
  have one (s : Bool) : e ∈ f.flatMap (read s) ↔ row s e ∈ f := by
    constructor
    · intro h
      obtain ⟨r,used,found⟩ := List.mem_flatMap.mp h
      exact (read_exact.mp found).symm ▸ used
    · intro h
      exact List.mem_flatMap.mpr ⟨row s e,h,read_exact.mpr rfl⟩
  exact ⟨one true,one false⟩

theorem retained_source (f : CNF Nat) : clauses (close (collect f)) ⊆ f := by
  have contained := iterate_sublist (collect f) ((collect f).1.length + (collect f).2.length)
  change (close (collect f)).1.Sublist (collect f).1 ∧
    (close (collect f)).2.Sublist (collect f).2 at contained
  intro r used
  rcases List.mem_append.mp used with left | right
  · obtain ⟨e,h,rfl⟩ := List.mem_map.mp left
    exact collect_exact.1.mp (contained.1.subset h)
  · obtain ⟨e,h,rfl⟩ := List.mem_map.mp right
    exact collect_exact.2.mp (contained.2.subset h)

theorem learn_sound {f : CNF Nat} {a : Assignment} (full : f.eval a = true) : (learn f).Holds a := by
  apply (parity_exact (close_closed (collect f)) a).mpr
  exact (CNF.eval_eq_true_iff ..).mpr fun r h =>
    (CNF.eval_eq_true_iff ..).mp full _ (retained_source f h)

theorem augment_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (augment q) a ↔ AffineUnitPropagation.Holds q a := by
  let p := close (collect q.2)
  change ((parity p ++ q.1).Holds a ∧ (keepUncovered (q.2,clauses p)).eval a = true) ↔
    (q.1.Holds a ∧ q.2.eval a = true)
  rw [holds_append]
  constructor
  · rintro ⟨⟨chart,old⟩,outside⟩
    have covered := (parity_exact (close_closed (collect q.2)) a).mp chart
    refine ⟨old,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases fromChart : r ∈ clauses p
    · exact (CNF.eval_eq_true_iff ..).mp covered r fromChart
    · have remaining : r ∈ keepUncovered (q.2,clauses p) :=
        List.mem_filter.mpr ⟨hr,by simp [fromChart]⟩
      exact (CNF.eval_eq_true_iff ..).mp outside r remaining
  · rintro ⟨old,model⟩
    refine ⟨⟨learn_sound model,old⟩,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r remaining
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp remaining).1

theorem pairSlice_exact (q : Query) (uv : Nat × Nat) (b c : Bool) (a : Assignment) :
    AffineUnitPropagation.Holds (pairSlice q uv b c) a ↔
      AffineUnitPropagation.Holds q a ∧ a uv.1 = b ∧ a uv.2 = c := by
  rw [pairSlice,augment_exact,slice_exact,slice_exact,and_assoc]

theorem settle_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (settle q) a ↔ AffineUnitPropagation.Holds q a :=
  (RankOneClosure.close_exact _ a).trans ((Implication.strengthen_exact _ a).trans
    ((MinimumClause.normalize_exact _ a).trans (RankOneClosure.close_exact _ a)))

theorem phaseImpossible_sound {q : Query} {uv : Nat × Nat} {b c : Bool}
    (dead : phaseImpossible q uv b c = true) {a : Assignment}
    (model : AffineUnitPropagation.Holds q a) (left : a uv.1 = b) (right : a uv.2 = c) : False := by
  have has := (pairSlice_exact q uv b c a).mpr ⟨model,left,right⟩
  have lifted := (settle_exact _ a).mpr has
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,lifted.1⟩
  simp [phaseImpossible,live] at dead

end CanonicalResidual.OppositeBinaryBalance
