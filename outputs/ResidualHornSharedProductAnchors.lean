import ResidualHornSharedProductClosureNative
import ResidualAffinePhaseMaskGramAlternationGuardedEnvelopeNative

/-! Condition all products of an anchor in two affine branches, saturate
each branch, then retain exactly their shared affine consequences. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open SharedJoinHardness (Frames Joint)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (same same_exact start)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded

set_option maxHeartbeats 2600000
set_option maxRecDepth 19500

abbrev Recipe := List ProductClosure.Pair × Equations
abbrev Context := Names × Recipe

def prepare (p : Frames) : Context := (coordinateNames p,(ProductClosure.prepare p).2)

def anchorRow (u v : Nat) (b : Bool) : Eqn :=
  ⟨product u v :: (if b then [single v] else []),false⟩

theorem anchorRow_exact (u v : Nat) (b : Bool) (a : Assignment) :
    (anchorRow u v b).Holds a ↔ a (product u v) = (b && a (single v)) := by
  cases b <;> cases h : a (product u v) <;> cases k : a (single v) <;>
    simp [anchorRow,AffineEquation.Holds,h,k,Bool.add_eq_xor,Bool.zero_eq_false]

def pins (ns : Names) (u : Nat) (b : Bool) : Equations :=
  pin (single u,b) :: ns.map (fun v => anchorRow u v b)

theorem pins_exact (ns : Names) (u : Nat) (b : Bool) (a : Assignment) :
    (pins ns u b).Holds a ↔ a (single u) = b ∧
      ∀ v ∈ ns,a (product u v) = (b && a (single v)) := by
  simp only [pins,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_map,
    AffineClauseVolume.pin_holds,anchorRow_exact]

def branch (ctx : Context) (F : Equations) (u : Nat) (b : Bool) : Equations :=
  let q : ProductClosure.Job := (pins ctx.1 u b ++ F,ctx.2)
  ProductClosure.install q (ProductClosure.finish q).1

theorem branch_inherits (ctx : Context) (F : Equations) (u : Nat) (b : Bool) : Nested F (branch ctx F u b) :=
  fun _ on => ((AffineRelativeBasis.holds_append ..).mp (ProductClosure.install_base on)).2

theorem branch_model {ctx : Context} {F : Equations} {a : Assignment} {u : Nat} (hu : u ∈ ctx.1)
    (valid : Coupled ctx.1 a)
    (pairsNamed : ∀ p ∈ ctx.2.1,p.1 ∈ ctx.1 ∧ p.2 ∈ ctx.1) (model : F.Holds a) :
    (branch ctx F u (a (single u))).Holds a := by
  apply ProductClosure.finish_preserves
  refine ⟨(AffineRelativeBasis.holds_append ..).mpr ⟨(pins_exact ..).mpr ⟨rfl,?_⟩,model⟩,?_⟩
  · intro v hv
    simpa only [Bool.mul_eq_and] using valid u hu v hv
  · intro uv huv
    have scope := pairsNamed uv huv
    simpa only [ProductClosure.genuine,ProductClosure.read,beq_iff_eq,Bool.mul_eq_and] using
      valid uv.1 scope.1 uv.2 scope.2

def atAnchor (ctx : Context) (F : Equations) (u : Nat) : Equations :=
  Envelope.join (pair (branch ctx F u false) (branch ctx F u true))

theorem atAnchor_strongest (ctx : Context) (F : Equations) (u : Nat) (G : Equations) :
    Nested G (atAnchor ctx F u) ↔ Nested G (branch ctx F u false) ∧ Nested G (branch ctx F u true) := by
  constructor
  · intro captured
    refine ⟨fun a ha => captured a (Envelope.join_contains _ a ((Envelope.pair_support ..).mpr (.inl ha))),
      fun a ha => captured a (Envelope.join_contains _ a ((Envelope.pair_support ..).mpr (.inr ha)))⟩
  · rintro ⟨left,right⟩
    exact Envelope.join_least fun a ok => ((Envelope.pair_support ..).mp ok).elim (left a) (right a)

theorem atAnchor_model {ctx : Context} {F : Equations} {a : Assignment} {u : Nat} (hu : u ∈ ctx.1)
    (valid : Coupled ctx.1 a)
    (pairsNamed : ∀ p ∈ ctx.2.1,p.1 ∈ ctx.1 ∧ p.2 ∈ ctx.1) (model : F.Holds a) :
    (atAnchor ctx F u).Holds a := by
  apply Envelope.join_contains
  apply (Envelope.pair_support ..).mpr
  have yes := branch_model hu valid pairsNamed model
  cases h : a (single u)
  · exact .inl (by simpa only [h] using yes)
  · exact .inr (by simpa only [h] using yes)

theorem atAnchor_inherits (ctx : Context) (F : Equations) (u : Nat) : Nested F (atAnchor ctx F u) :=
  (atAnchor_strongest ctx F u F).mpr ⟨branch_inherits ctx F u false,branch_inherits ctx F u true⟩

def harvest (ctx : Context) (F : Equations) : Equations := ctx.1.flatMap (atAnchor ctx F)

def next (ctx : Context) (F : Equations) : Equations := Envelope.compressFrame (harvest ctx F ++ F)

def sweep (ctx : Context) (F : Equations) : Equations :=
  let output := next ctx F
  if same output F then F else output

theorem next_exact (ctx : Context) (F : Equations) (a : Assignment) :
    (next ctx F).Holds a ↔ F.Holds a ∧ ∀ u ∈ ctx.1,(atAnchor ctx F u).Holds a := by
  rw [next,Envelope.compressFrame_exact,AffineRelativeBasis.holds_append]
  simp only [harvest,AffineSystem.Holds,List.forall_mem_flatMap]
  exact and_comm

theorem sweep_inherits (ctx : Context) (F : Equations) : Nested F (sweep ctx F) := by
  by_cases h : same (next ctx F) F = true
  · simp [sweep,h,Nested]
  · intro a on
    rw [show sweep ctx F = next ctx F by simp [sweep,h]] at on
    exact ((next_exact ctx F a).mp on).1

theorem sweep_model {ctx : Context} {F : Equations} {a : Assignment}
    (pairsNamed : ∀ p ∈ ctx.2.1,p.1 ∈ ctx.1 ∧ p.2 ∈ ctx.1) (on : F.Holds a) (coupled : Coupled ctx.1 a) :
    (sweep ctx F).Holds a := by
  by_cases h : same (next ctx F) F = true
  · simpa [sweep,h] using on
  · simpa [sweep,h] using (next_exact ctx F a).mpr ⟨on,fun _ hu => atAnchor_model hu coupled pairsNamed on⟩

theorem sweep_fixed_iff (ctx : Context) (F : Equations) :
    sweep ctx F = F ↔ ∀ u ∈ ctx.1,Nested (atAnchor ctx F u) F := by
  have sem : same (next ctx F) F = true ↔ ∀ u ∈ ctx.1,Nested (atAnchor ctx F u) F := by
    rw [same_exact]
    refine ⟨fun h u hu a ha => ((next_exact ctx F a).mp ((h a).mpr ha)).2 u hu,
      fun all a => ⟨fun on => ((next_exact ctx F a).mp on).1,fun on => ?_⟩⟩
    exact (next_exact ctx F a).mpr ⟨on,fun u hu => all u hu a on⟩
  rw [← sem]
  by_cases h : same (next ctx F) F = true
  · simp [sweep,h]
  · have ne : next ctx F ≠ F := by
      intro eq
      apply h
      rw [eq,same_exact]
      exact fun _ => Iff.rfl
    simp [sweep,h,ne]

theorem sweep_keeps_anchors (ctx : Context) (F : Equations) {u : Nat} (used : u ∈ ctx.1) :
    Nested (atAnchor ctx F u) (sweep ctx F) := by
  by_cases h : same (next ctx F) F = true
  · simpa [sweep,h] using (sweep_fixed_iff ctx F).mp (by simp [sweep,h]) u used
  · intro a on
    rw [show sweep ctx F = next ctx F by simp [sweep,h]] at on
    exact ((next_exact ctx F a).mp on).2 u used

theorem iterate_inherits (ctx : Context) (F : Equations) (n : Nat) : Nested F ((sweep ctx)^[n] F) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun a h => ih a (sweep_inherits ctx _ a h)

theorem iterate_preserves {ctx : Context} {F : Equations} {a : Assignment}
    (pairsNamed : ∀ p ∈ ctx.2.1,p.1 ∈ ctx.1 ∧ p.2 ∈ ctx.1) (n : Nat)
    (model : F.Holds a) (coupled : Coupled ctx.1 a) : ((sweep ctx)^[n] F).Holds a := by
  induction n with
  | zero => exact model
  | succ n ih => rw [Function.iterate_succ_apply']; exact sweep_model pairsNamed ih coupled

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors
