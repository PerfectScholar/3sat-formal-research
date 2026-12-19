import ResidualOppositeBinarySeparatedMixedNative

/-! A learned affine board can still route both probe pins independently
provided its shell and exterior parts have the same joint models. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive (pinState_holds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
  (slice slice_exact)
open ConditionalPartitionParity.Transversal.Range (activeEdge)
open AffineRelativeBasis (holds_append)
open AffineRows (Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2450000

def routedSlice (p : Zone) (q : Query) (u : Nat) (a : Bool) : Query :=
  if p u then slice q u a else q

private theorem route_located {p : Zone} {q : Query} (scope : located p q) (u : Nat) (a : Bool) :
    located p (routedSlice p q u a) := by
  cases h : p u
  · simpa [routedSlice,h] using scope
  · simpa [routedSlice,h] using slice_located scope h a

private theorem off_restrict {p : Zone} {f : CNF Nat} (scope : bodyOn p f)
    {u : Nat} (off : p u = false) (a : Bool) : f.restrict u a = f := by
  apply CNF.restrict_eq_self_of_notMem_vars
  intro hit
  obtain ⟨r,member,s,lit⟩ := CNF.mem_vars.mp hit
  exact Bool.false_ne_true (off.symm.trans (scope r member (u,s) lit))

private theorem slice_holds (q : Query) (u : Nat) (a : Bool) (m : Assignment) :
    (slice q u a).1.Holds m ↔ m u = a ∧ q.1.Holds m := pinState_holds q u a m

private theorem route_one {p : Zone} {l q j : Query} (onL : located p l)
    (onR : located (other p) q) (board : boardEq j.1 (joined l q).1)
    (rows : j.2 = (joined l q).2) (u : Nat) (a : Bool) :
    let x := routedSlice p l u a
    let y := routedSlice (other p) q u a
    boardEq (slice j u a).1 (joined x y).1 ∧ (slice j u a).2 = (joined x y).2 := by
  have restricts : (slice j u a).2 = l.2.restrict u a ++ q.2.restrict u a := by
    change j.2.restrict u a = _
    rw [rows]
    simp [joined,CNF.restrict,List.filter_append,List.map_append]
  cases side : p u
  · have right : other p u = true := by simp [other,side]
    simp only [routedSlice,side,right,Bool.false_eq_true,ite_false,ite_true]
    refine ⟨fun m => ?_,?_⟩
    · simp only [joined,slice_holds,holds_append,board m]; tauto
    · exact restricts.trans (by rw [off_restrict onL.2 side a]; rfl)
  · have right : other p u = false := by simp [other,side]
    simp only [routedSlice,side,right,Bool.false_eq_true,ite_false,ite_true]
    refine ⟨fun m => ?_,?_⟩
    · simp only [joined,slice_holds,holds_append,board m]; tauto
    · exact restricts.trans (by rw [off_restrict onR.2 right a]; rfl)

def routedPair (p : Zone) (q : Query) (uv : Edge) (a c : Bool) : Query :=
  routedSlice p (routedSlice p q uv.1 a) uv.2 c

private theorem keep_unreadable {p : Zone} {q : Query} {u : Nat} {a : Bool}
    (width : ∀ r ∈ q.2, r.length ≤ 2) (noRows : ∀ s e, row s e ∉ q.2) :
    ∀ s e, row s e ∉ (routedSlice p q u a).2 := by
  intro s e
  cases h : p u
  · simpa [routedSlice,h] using noRows s e
  · intro read
    have still : row s e ∈ (slice q u a).2 := by simpa [routedSlice,h] using read
    obtain ⟨r,src,spared,eq⟩ := CNF.mem_restrict.mp still
    have sub : (row s e).Sublist r := eq ▸ List.filter_sublist
    have kept : r.length = 2 := by
      have lower : 2 ≤ r.length := sub.length_le
      exact Nat.le_antisymm (width r src) lower
    have same : row s e = r := sub.eq_of_length (by simp [row,kept])
    exact noRows s e (same.symm ▸ src)

private theorem route_width {p : Zone} {q : Query} {u : Nat} {a : Bool}
    (width : ∀ r ∈ q.2, r.length ≤ 2) :
    ∀ r ∈ (routedSlice p q u a).2, r.length ≤ 2 := by
  intro r used
  cases side : p u
  · exact width r (by simpa [routedSlice,side] using used)
  · have member : r ∈ (slice q u a).2 := by simpa [routedSlice,side] using used
    obtain ⟨src,inQ,_,eq⟩ := CNF.mem_restrict.mp member
    have sub : r.Sublist src := eq ▸ List.filter_sublist
    exact sub.length_le.trans (width src inQ)

private theorem local_width (b : Bool) : ∀ r ∈ localRows b, r.length ≤ 2 := by
  intro r member
  cases b <;> simp only [localRows,activeEdge,ite_true,Bool.false_eq_true,ite_false,
    List.mem_cons,List.not_mem_nil,or_false] at member <;>
    rcases member with rfl | rfl <;> decide

theorem routed_probe_exact {L : Equations} {q j : Query} (b : Bool)
    (inL : boardOn low L) (inR : located (other low) q)
    (board : boardEq j.1 (L ++ q.1)) (rows : j.2 = localRows b ++ q.2)
    (uv : Edge) (a c : Bool) :
    phaseImpossible j uv a c =
      (!(XORSAT.solve (settle (routedPair low (L,localRows b) uv a c)).1) ||
        !(XORSAT.solve (settle (augment (routedPair (other low) q uv a c))).1)) := by
  let l : Query := (L,localRows b)
  have left : located low l := ⟨inL,(localShell_located b).2⟩
  have x := route_one left inR board rows uv.1 a
  have left' := route_located left uv.1 a
  have right' := route_located inR uv.1 a
  have y := route_one left' right' x.1 x.2 uv.2 c
  have no : ∀ s e, row s e ∉ (routedPair low l uv a c).2 :=
    keep_unreadable (route_width (local_width b)) (keep_unreadable (local_width b) (fun _ _ => localRows_no_uniform))
  have pieces := augment_separates_unreadable y.1 y.2 no
  have eq := settle_solve_product (route_located left' uv.2 c)
    (augment_located (route_located right' uv.2 c)) pieces.1 pieces.2
  change (!XORSAT.solve (settle (augment (slice (slice j uv.1 a) uv.2 c))).1) = _
  rw [eq,Bool.not_and]
  rfl

end CanonicalResidual.OppositeBinaryBalance.Separated
