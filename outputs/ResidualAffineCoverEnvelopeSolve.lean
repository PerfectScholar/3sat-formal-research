import ResidualAffineCoverEnvelope

namespace CanonicalResidual.PhaseJoin.AffineCoverEnvelope

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT blocked mem_blocked)
open AffineClauseVolume (Covered worlds mem_worlds)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (implies implies_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage (mass mass_exact)

set_option maxRecDepth 11000
set_option maxHeartbeats 5100000

def budget (b : Band) : Nat := b.1.length + b.2.length

def volume (f : Equations) (b : Band) : Nat :=
  mass (budget b) (f,b.1) - mass (budget b) (f,b.2)

theorem blocked_difference {q : Query} {b : Band} (hit : compress q = some b) (s : Finset Nat) :
    blocked s q.1 q.2 = worlds s (b.1 ++ q.1) \ worlds s (b.2 ++ q.1) := by
  classical
  ext a
  have law := compress_exact hit (AffineClauseVolume.extend s a)
  have inner := (compress_inherits hit (AffineClauseVolume.extend s a)).1
  have outer := (compress_inherits hit (AffineClauseVolume.extend s a)).2
  simp only [mem_blocked,Finset.mem_sdiff,mem_worlds,holds_append]
  change Hits q (AffineClauseVolume.extend s a) ↔ _
  rw [law]
  tauto

theorem volume_exact {q : Query} {b : Band} (hit : compress q = some b) {s : Finset Nat}
    (base : Covered s q.1) (outer : Covered s b.1) (inner : Covered s b.2) :
    volume q.1 b * (worlds s q.1).card = 2^(budget b) * (blocked s q.1 q.2).card := by
  classical
  have part : worlds s (b.2 ++ q.1) ⊆ worlds s (b.1 ++ q.1) := by
    intro a ha
    simp only [mem_worlds,holds_append] at ha ⊢
    exact ⟨(compress_inherits hit _).1 ha.1,ha.2⟩
  have left := mass_exact base outer (Nat.le_add_right b.1.length b.2.length)
  have right := mass_exact base inner (Nat.le_add_left b.2.length b.1.length)
  rw [volume,budget,Nat.sub_mul,left,right,blocked_difference hit,Finset.card_sdiff_of_subset part,Nat.mul_sub]

def solveBand (p : Equations × Band) : Bool := !implies (p.1,p.2.1) || XORSAT.solve p.2.2

theorem solveBand_exact {q : Query} {b : Band} (hit : compress q = some b) :
    solveBand (q.1,b) = true ↔ AffineCoverLeaf.SAT q := by
  classical
  have outside : (!implies (q.1,b.1)) = true ↔ ∃ a : Assignment,q.1.Holds a ∧ ¬ b.1.Holds a := by
    simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,implies_exact,not_forall,exists_prop]
  simp only [solveBand,Bool.or_eq_true,outside,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable]
  constructor
  · rintro (⟨a,base,notH⟩ | ⟨a,inner⟩)
    · exact ⟨a,base,fun d hd block => notH ((compress_exact hit a).mp ⟨base,d,hd,block⟩).1⟩
    · have hg := (compress_inherits hit a).1 inner
      have base := (compress_inherits hit a).2 hg
      exact ⟨a,base,fun d hd block => ((compress_exact hit a).mp ⟨base,d,hd,block⟩).2 inner⟩
  · rintro ⟨a,base,keep⟩
    by_cases h : b.1.Holds a
    · apply Or.inr
      refine ⟨a,?_⟩
      by_contra no
      obtain ⟨_,d,used,block⟩ := (compress_exact hit a).mpr ⟨h,no⟩
      exact keep d used block
    · exact Or.inl ⟨a,base,h⟩

def run (q : Query) : Option Bool :=
  (compress q).elim (AffineCoverLeaf.run q) fun b => some (solveBand (q.1,b))

theorem run_exact {q : Query} {out : Bool} (hit : run q = some out) : out = true ↔ AffineCoverLeaf.SAT q := by
  cases found : compress q with
  | none => exact AffineCoverLeaf.run_exact (by simpa [run,found] using hit)
  | some b =>
    have eq : solveBand (q.1,b) = out := by simpa [run,found] using hit
    rw [← eq]
    exact solveBand_exact found

private abbrev familyEncode := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

def runCNF (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then run ([],familyEncode f) else none

theorem runCNF_exact {f : CNF Nat} {out : Bool} (hit : runCNF f = some out) :
    out = true ↔ f ∈ EUThreeSAT := by
  unfold runCNF at hit
  split at hit
  · rename_i well
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp well
    have plain : AffineCoverLeaf.SAT ([],familyEncode f) ↔
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat (familyEncode f) := by
      simp [AffineCoverLeaf.SAT,CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,AffineSystem.Holds]
    exact (run_exact hit).trans (plain.trans
      ((CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_sat shape).trans
        (and_iff_right shape).symm))
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverEnvelope

