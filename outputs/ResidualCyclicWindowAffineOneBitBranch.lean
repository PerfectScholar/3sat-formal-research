import ResidualCyclicWindowAffineZeroSeamsNative

/-! A one-bit leaf has four possible feasible relations. Each relation is
represented by zero or one affine equation, so leaf choices need not be multiplied. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names localRows)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 2500000
set_option maxRecDepth 15500

def one (es : Rows) (g : Names) : Option Eqn :=
  let rows := CutStream.cutRows es g
  if rows.length ≤ 1 then some (rows.headD Pair.pad) else none

theorem one_axes {es : Rows} {g : Names} {e : Eqn} (got : one es g = some e) :
    CutStream.axes es g = some (e,Pair.pad) := by
  unfold one at got
  unfold CutStream.axes
  generalize CutStream.cutRows es g = rows at got ⊢
  rcases rows with _ | ⟨r,_ | ⟨q,rest⟩⟩ <;> cases got <;> rfl

def bitAt (g : Names) (e : Eqn) (a : Nat → Bool) : Bool := parity (mask e g) a

def pin (g : Names) (e : Eqn) (b : Bool) : Eqn := ⟨mask e g,b⟩

def blockQuery (s : State) (g : Names) (extra : Rows) : State :=
  (Marginal.projectTo (s.1 ++ extra) g,TwoTerminal.localRows s.2 g)

def LeafFeasible (s : State) (g : Names) (b : Eqn) (want : Bool) : Prop :=
  ∃ a, s.1.Holds a ∧ (TwoTerminal.localRows s.2 g).eval a = true ∧ bitAt g b a = want

theorem blockQuery_exact (s : State) {g : Names} (extra : Rows)
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) :
    Satisfiable (blockQuery s g extra) ↔ Satisfiable (s.1 ++ extra,TwoTerminal.localRows s.2 g) :=
  projectAway_sat (s.1 ++ extra,TwoTerminal.localRows s.2 g) (outsideNames (s.1 ++ extra) g)
    (fun v hv => by simp [outsideNames,inside hv])

theorem leafQuery_exact (s : State) {g : Names} (e : Eqn) (b : Bool)
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) :
    Satisfiable (blockQuery s g [pin g e b]) ↔ LeafFeasible s g e b := by
  rw [blockQuery_exact s _ inside]
  apply exists_congr
  intro a
  change ((s.1 ++ [pin g e b]) : Rows).Holds a ∧ (TwoTerminal.localRows s.2 g).eval a = true ↔ _
  rw [holds_append]
  have isPin : AffineSystem.Holds ([pin g e b] : Rows) a ↔ bitAt g e a = b := by
    simp [AffineSystem.Holds,pin,AffineEquation.Holds,bitAt,parity]
  rw [isPin]
  tauto

/-- A permitted subset of a single bit is a tautology, a pin, or an inconsistency. -/
def restrictions (g : Names) (e : Eqn) (lo hi : Bool) : Rows :=
  match lo,hi with
  | true,true => []
  | true,false => [pin g e false]
  | false,true => [pin g e true]
  | false,false => [⟨[],true⟩]

theorem restrictions_exact (g : Names) (e : Eqn) (lo hi : Bool) (a : Nat → Bool) :
    (restrictions g e lo hi).Holds a ↔ (if bitAt g e a then hi else lo) = true := by
  have target (t : Bool) : (pin g e t).Holds a ↔ bitAt g e a = t := Iff.rfl
  have impossible : ¬ (⟨[],true⟩ : Eqn).Holds a := by
    exact Bool.false_ne_true
  cases lo <;> cases hi <;> cases h : bitAt g e a <;>
    simp [restrictions,AffineSystem.Holds,target,impossible,h]

abbrev Leaf := Names × Eqn

def LeafBound (s : State) (l : Leaf) (a : Nat → Bool) : Prop :=
  LeafFeasible s l.1 l.2 (bitAt l.1 l.2 a)

private theorem replace_leaf {s : State} {g : Names} {e : Eqn} (built : one s.1 g = some e)
    {a b : Nat → Bool} (ha : s.1.Holds a) (hb : s.1.Holds b)
    (sig : bitAt g e b = bitAt g e a) :
    s.1.Holds (CutStream.splice g b a) := by
  have equal : CutStream.signature g (e,Pair.pad) b = CutStream.signature g (e,Pair.pad) a := by
    apply Prod.ext
    · exact sig
    · rfl
  exact (CutStream.splice_exact (one_axes built) hb ha).mpr equal

def LeavesFit (s : State) (ls : List Leaf) (a : Nat → Bool) : Prop :=
  ∀ l ∈ ls,(TwoTerminal.localRows s.2 l.1).eval a = true

/-- All leaf witnesses can be inserted independently. The common affine
witness need retain only one permissible bit for each leaf. -/
theorem glue_leaves (s : State) (ls : List Leaf) (center : Names) {a : Nat → Bool}
    (source : s.1.Holds a) (built : ∀ l ∈ ls,one s.1 l.1 = some l.2)
    (locality : ∀ l ∈ ls,CutStream.LocalOn (TwoTerminal.localRows s.2 l.1) l.1)
    (pairwise : ls.Pairwise (fun x y => CutStream.Apart x.1 y.1))
    (apart : ∀ l ∈ ls,CutStream.Apart l.1 center)
    (good : ∀ l ∈ ls,LeafBound s l a) :
    ∃ b, s.1.Holds b ∧ LeavesFit s ls b ∧
      (∀ v ∈ center,b v = a v) := by
  induction ls generalizing center a with
  | nil => exact ⟨a,source,by simp [LeavesFit],fun _ _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pairwise
    obtain ⟨w,hw,okay,bit⟩ := good l List.mem_cons_self
    let c := CutStream.splice l.1 w a
    have valid : s.1.Holds c := replace_leaf (built l List.mem_cons_self) source hw bit
    have preserved (v : Nat) (hv : v ∉ l.1) : c v = a v := by simp [c,CutStream.splice,hv]
    have agrees (r : Leaf) (hr : r ∈ ls) : bitAt r.1 r.2 c = bitAt r.1 r.2 a := by
      unfold bitAt parity
      rw [List.map_congr_left (g := a)]
      intro v hv
      exact preserved v (first r hr v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2))
    have tailGood (r : Leaf) (hr : r ∈ ls) : LeafBound s r c := by
      unfold LeafBound
      rw [agrees r hr]
      exact good r (List.mem_cons_of_mem _ hr)
    have preserveMore (r : Leaf) (hr : r ∈ ls) : CutStream.Apart r.1 (center ++ l.1) := by
      intro v hv touch
      rcases List.mem_append.mp hv with inCenter | inHead
      · exact apart r (List.mem_cons_of_mem _ hr) v inCenter touch
      · exact first r hr v touch inHead
    obtain ⟨b,hb,fits,same⟩ := ih (center ++ l.1) valid
      (fun r hr => built r (List.mem_cons_of_mem _ hr))
      (fun r hr => locality r (List.mem_cons_of_mem _ hr)) tail preserveMore tailGood
    refine ⟨b,hb,?_,fun v hv => (same v (List.mem_append_left _ hv)).trans
      (preserved v (apart l List.mem_cons_self v hv))⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | fromTail
    · have localL := locality r List.mem_cons_self
      have identical : (TwoTerminal.localRows s.2 r.1).eval b = (TwoTerminal.localRows s.2 r.1).eval w := by
        apply CNF.eval_congr
        intro v hv
        have use := localL hv
        exact (same v (List.mem_append_right _ use)).trans (by simp [c,CutStream.splice,use])
      exact identical.trans okay
    · exact fits r fromTail

#print axioms one_axes
#print axioms blockQuery_exact
#print axioms leafQuery_exact
#print axioms restrictions_exact
#print axioms glue_leaves

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch
