import ResidualAffineDenialOrbitSparseHull
import ResidualAffineDenialOrbitAffineComplementPartialSweep

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open PeriodQuotient (Good)

set_option maxHeartbeats 5200000
set_option maxRecDepth 21500

def pairRequest (p : Feedback.Input) (left right : Table) : Request :=
  (((Feedback.origin p).1,(left,right)),Feedback.names p)

def learned (p : Feedback.Input) : Equations :=
  p.2.flatMap fun left => p.2.flatMap fun right => SparseHull.hull (pairRequest p left right)

theorem learned_eq {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) :
    learned p = p.2.flatMap (fun left => p.2.flatMap fun right => hull (pairRequest p left right)) := by
  unfold learned
  apply List.flatMap_congr
  intro left inLeft
  apply List.flatMap_congr
  intro right inRight
  exact SparseHull.hull_eq (p := pairRequest p left right) ⟨good left inLeft,good right inRight⟩

def enriched (p : Feedback.Input) : Feedback.Input :=
  (Feedback.bare ((Feedback.origin p).1 ++ learned p),p.2)

theorem learned_models {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t)
    {a : Assignment} (model : Feedback.Models (Feedback.origin p) a) : (learned p).Holds a := by
  intro e he
  obtain ⟨left,inLeft,found⟩ := List.mem_flatMap.mp he
  obtain ⟨right,inRight,inHull⟩ := List.mem_flatMap.mp found
  rw [SparseHull.hull_eq (p := pairRequest p left right) ⟨good left inLeft,good right inRight⟩] at inHull
  exact hull_sound (p := pairRequest p left right) ⟨good left inLeft,good right inRight⟩
    (XORSAT.nodup_labels _) ⟨model.1,model.2 left inLeft,model.2 right inRight⟩ e inHull

theorem learned_entails_pair {p : Feedback.Input} {l r : Table} {G : Equations}
    (hl : l ∈ p.2) (hr : r ∈ p.2) (good : GoodInput (pairRequest p l r).1)
    (consequence : AffineOracleHull.Covers (Models (pairRequest p l r).1) (Feedback.names p) G)
    {a : Assignment} (learns : (learned p).Holds a) : G.Holds a := by
  refine (hull_exact (p := pairRequest p l r) good (XORSAT.nodup_labels _)).2 G consequence a ?_
  intro e he
  have used : e ∈ SparseHull.hull (pairRequest p l r) := by rwa [SparseHull.hull_eq good]
  exact learns e (List.mem_flatMap.mpr ⟨l,hl,List.mem_flatMap.mpr ⟨r,hr,used⟩⟩)

theorem enriched_models {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) (a : Assignment) :
    Feedback.Models (Feedback.origin (enriched p)) a ↔ Feedback.Models (Feedback.origin p) a := by
  simp only [Feedback.Models,Feedback.origin,enriched,bare_conditioned,holds_append]
  constructor
  · rintro ⟨⟨base,_⟩,clear⟩
    exact ⟨base,clear⟩
  · intro original
    exact ⟨⟨original.1,learned_models good original⟩,original.2⟩

def run (p : Feedback.Input) : Option Bool := Partial.run (enriched p)

def refutes (p : Feedback.Input) : Bool := run p == some false

theorem run_exact {p : Feedback.Input} {b : Bool} (good : ∀ t ∈ p.2, Good t) (hit : run p = some b) :
    b = true ↔ Survives p :=
  (Partial.run_exact (p := enriched p) good hit).trans (exists_congr (enriched_models good))

theorem refutes_sound {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) (hit : refutes p = true)
    {a : Assignment} (fit : (CollectiveCover.conditioned p.1).Holds a) :
    ∃ t ∈ p.2, signature t.1 a ∈ t.2 := by
  classical
  by_contra no
  push Not at no
  exact Bool.false_ne_true ((run_exact good (beq_iff_eq.mp hit)).mpr ⟨a,fit,no⟩)

#print axioms decidePair_exact
#print axioms hull_exact
#print axioms learned_eq
#print axioms learned_entails_pair
#print axioms enriched_models
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull
