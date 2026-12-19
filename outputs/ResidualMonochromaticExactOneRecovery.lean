import ResidualMonochromaticLinearRecovery
import ResidualLinearEncodingRecovery
import ResidualAffineEmptyThreeRecovery

/-! Recognize the exact-one source after the neutral and occurrence-copy layers. -/
namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseLinearPadding (home)
open SemanticSupport SemanticPivotFactor
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

local notation "Reader" => LinearEncoding.Recovery.readEncoding
local notation "sameRows" => AffineEmptyThreeEncoding.Recovery.sameRows
local notation "sameRowsExact" => AffineEmptyThreeEncoding.Recovery.sameRows_exact

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Undo the home-name scaling before parsing occurrence-copy packets. -/
def unscale (f : CNF Nat) : CNF Nat := f.relabel (· / 16)

private theorem scale_left (v : Nat) : home v / 16 = v := by simp [home,Nat.mul_comm]

private theorem home_injective : Function.Injective home :=
  fun _ _ eq => (scale_left _).symm.trans ((congrArg (· / 16) eq).trans (scale_left _))

private theorem unscale_relabel (f : CNF Nat) : unscale (f.relabel home) = f := by
  have lit (l : Literal Nat) : Prod.map (· / 16) id (Prod.map home id l) = l := by
    cases l
    simp [scale_left]
  unfold unscale CNF.relabel
  rw [List.map_map]
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,id_eq,Clause.relabel,List.map_map]
  conv_rhs => rw [← List.map_id r]
  exact List.map_congr_left fun l _ => lit l

private theorem unscale_dedup (f : CNF Nat) :
    unscale ((f.relabel home).dedup) = f.dedup := by
  have inj : Function.Injective (Clause.relabel home) := by
    intro r s eq
    have undo (x : Clause Nat) : (x.relabel home).relabel (· / 16) = x := by
      have same := unscale_relabel [x]
      exact List.cons.inj same |>.1
    rw [← undo r,← undo s,eq]
  unfold CNF.relabel
  rw [List.dedup_map_of_injective inj]
  exact unscale_relabel _

def positiveRow (r : Clause Nat) : Bool := r.all Prod.snd

def readPositive (f : CNF Nat) : CNF Nat :=
  if f == Barrier.acceptingSource then [] else f.filter positiveRow

def read (f : CNF Nat) : CNF Nat := readPositive (Reader (unscale f))

def normalized (p : CNF Nat) : CNF Nat := Barrier.source (toEUThreeSAT p)

def rebuild (p : CNF Nat) : CNF Nat := (LinearEncoding.reduce (toEUThreeSAT p)).relabel home

private theorem length_compiled (p : CNF Nat) : (p.flatMap EUThreeSAT.clause).length = 5 * p.length := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    simp only [List.flatMap_cons,List.length_append, List.length_cons,ih]
    have count : (EUThreeSAT.clause r).length = 5 := rfl
    rw [count]
    omega

private theorem packet_positive {r : Clause Nat} (width : r.length = 3) (pos : positiveRow r = true) :
    (EUThreeSAT.clause r).filter positiveRow = [r] := by
  obtain ⟨⟨a,ab⟩,⟨b,bb⟩,⟨c,cb⟩,rfl⟩ := List.length_eq_three.mp width
  obtain rfl : ab = true := List.all_eq_true.mp pos (a,ab) (by simp)
  obtain rfl : bb = true := List.all_eq_true.mp pos (b,bb) (by simp)
  obtain rfl : cb = true := List.all_eq_true.mp pos (c,cb) (by simp)
  simp [EUThreeSAT.clause,Clause.oneThreeEncoding,positiveRow,Std.Sat.Literal.negate]

private theorem filter_compiled {p : CNF Nat} (shape : PositiveOneInExactThreeSAT.syntaxCheck p = true) :
    (p.flatMap EUThreeSAT.clause).filter positiveRow = p := by
  have sourceShape := (PositiveOneInExactThreeSAT.syntaxCheck_iff p).mp shape
  rw [List.filter_flatMap]
  have same : p.flatMap (fun r => (EUThreeSAT.clause r).filter positiveRow) =
      p.flatMap (fun r => [r]) := by
    apply List.flatMap_congr
    intro r hr
    exact packet_positive (sourceShape.1 r hr).1 (List.all_eq_true.mp sourceShape.2 r hr)
  simpa using same

private theorem ordinary_syntax {p : CNF Nat}
    (shape : PositiveOneInExactThreeSAT.syntaxCheck p = true) :
    EUThreeSAT.syntaxCheck (toEUThreeSAT p) = true := by
  rw [EUThreeSAT.syntaxCheck_iff,toEUThreeSAT,ite_eq_left shape]
  intro r hr
  obtain ⟨q,hq,whereFrom⟩ := List.mem_flatMap.mp hr
  have width := (PositiveOneInExactThreeSAT.syntaxCheck_iff p).mp shape |>.1
  exact EUThreeSAT.exact_clause q (width q hq) r whereFrom

theorem read_normalized {p : CNF Nat} (valid : PositiveOneInExactThreeSAT.syntaxCheck p = true) :
    readPositive (normalized p) = p := by
  have good := ordinary_syntax valid
  unfold normalized Barrier.source
  rw [ite_eq_left good,toEUThreeSAT,ite_eq_left valid]
  by_cases emp : p = []
  · subst p
    decide +kernel
  · have length := length_compiled p
    have nonempty : p.flatMap EUThreeSAT.clause ≠ [] := by
      intro no
      rw [no,List.length_nil] at length
      exact emp (List.length_eq_zero_iff.mp (by omega))
    have diff : p.flatMap EUThreeSAT.clause ≠ Barrier.acceptingSource := by
      intro same
      rw [same] at length
      have one : Barrier.acceptingSource.length = 1 := rfl
      omega
    simp only [List.isEmpty_iff,ite_eq_right nonempty,readPositive,beq_iff_eq,ite_eq_right diff]
    exact filter_compiled valid

theorem read_rebuild {p : CNF Nat} (valid : PositiveOneInExactThreeSAT.syntaxCheck p = true) :
    read (rebuild p).dedup = p := by
  have shape := (Barrier.source_shape (toEUThreeSAT p)).1
  unfold read rebuild LinearEncoding.reduce
  rw [unscale_dedup,LinearEncoding.Recovery.read_encode_dedup (fun r hr => (shape r hr).1)]
  exact read_normalized valid

theorem rebuilt_length {p : CNF Nat} (valid : PositiveOneInExactThreeSAT.syntaxCheck p = true)
    (nonempty : p ≠ []) : (rebuild p).length = 245 * p.length := by
  have long : 0 < (p.flatMap EUThreeSAT.clause).length := by
    rw [length_compiled]
    have hp : p.length ≠ 0 := fun h => nonempty (List.length_eq_zero_iff.mp h)
    omega
  have off : p.flatMap EUThreeSAT.clause ≠ [] := fun h => by simp [h] at long
  change ((LinearEncoding.encode (normalized p)).relabel home).length = _
  rw [show ∀ f : CNF Nat, (f.relabel home).length = f.length from fun f => List.length_map _,
    LinearEncoding.encode_rows]
  unfold normalized Barrier.source
  rw [ite_eq_left (ordinary_syntax valid),toEUThreeSAT,ite_eq_left valid]
  simp only [List.isEmpty_iff,ite_eq_right off,length_compiled]
  omega

def verify (f p : CNF Nat) : Bool :=
  PositiveOneInExactThreeSATThree.syntaxCheck p && sameRows f (rebuild p)

def recoverPositive (f : CNF Nat) : Option (CNF Nat) :=
  let core := NeutralFlood.prepare 8 f
  let p := read core
  if verify core p then some p else none

theorem recover_shape {f p : CNF Nat} (hit : recoverPositive f = some p) :
    PositiveOneInExactThreeSATThree.syntaxCheck p = true := by
  unfold recoverPositive at hit
  dsimp only at hit
  split at hit
  · rename_i ok
    cases Option.some.inj hit
    simp only [verify,Bool.and_eq_true] at ok
    exact ok.1
  · contradiction

theorem recover_sat {f p : CNF Nat} (hit : recoverPositive f = some p) :
    f.Satisfiable ↔ p.OneSatisfiable := by
  unfold recoverPositive at hit
  dsimp only at hit
  split at hit
  · rename_i ok
    cases Option.some.inj hit
    simp only [verify,Bool.and_eq_true] at ok
    obtain ⟨valid,rows⟩ := ok
    obtain ⟨first,second⟩ := (sameRowsExact _ _).mp rows
    have shared : (NeutralFlood.prepare 8 f).Satisfiable ↔
        (rebuild (read (NeutralFlood.prepare 8 f))).Satisfiable := by
      refine exists_congr fun a => ?_
      rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
      exact ⟨fun h r hr => h r (second hr),fun h r hr => h r (first hr)⟩
    apply (NeutralFlood.prepare_sat 8 f).symm.trans (shared.trans ?_)
    rw [rebuild,CNF.satisfiable_relabel home_injective,LinearEncoding.reduce_preserves,
      mem_EUThreeSAT_toEUThreeSAT_iff]
    let p := read (NeutralFlood.prepare 8 f)
    have guard := (PositiveOneInExactThreeSATThree.syntaxCheck_iff p).mp valid
    rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck]
    exact and_iff_right ((PositiveOneInExactThreeSAT.syntaxCheck_iff p).mpr ⟨guard.1,guard.2.1⟩)
  · contradiction

private theorem positive_shape (f : CNF Nat) :
    PositiveOneInExactThreeSATThree.syntaxCheck (toPositiveOneInExactThreeSATThree f) = true :=
  (PositiveOneInExactThreeSATThree.syntaxCheck_iff _).mpr
    ⟨exactClauses_toPositiveOneInExactThreeSATThree f,positive_toPositiveOneInExactThreeSATThree f,
      count_vars_toPositiveOneInExactThreeSATThree_le f⟩

theorem recover_compiled {p : CNF Nat}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) :
    recoverPositive (pad (LinearEncoding.reduce (toEUThreeSAT p))).dedup = some p := by
  have ordinary : PositiveOneInExactThreeSAT.syntaxCheck p = true := by
    have h := (PositiveOneInExactThreeSATThree.syntaxCheck_iff p).mp valid
    exact (PositiveOneInExactThreeSAT.syntaxCheck_iff p).mpr ⟨h.1,h.2.1⟩
  have shape := (LinearEncoding.reduce_linear (toEUThreeSAT p)).1
  have core : NeutralFlood.prepare 8 (pad (LinearEncoding.reduce (toEUThreeSAT p))).dedup =
      (rebuild p).dedup := recover _ fun r hr => by rw [(shape.1 r hr).2]; decide
  have check : sameRows (rebuild p).dedup (rebuild p) = true :=
    (sameRowsExact _ _).mpr ⟨List.dedup_subset _,List.subset_dedup _⟩
  unfold recoverPositive
  dsimp only
  rw [core,read_rebuild ordinary]
  simp [verify,valid,check]

attribute [local irreducible] toPositiveOneInExactThreeSATThree in
theorem recover_image (f : CNF Nat) :
    recoverPositive (HardImage.image f) = some (toPositiveOneInExactThreeSATThree f) :=
  recover_compiled (positive_shape f)

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne
