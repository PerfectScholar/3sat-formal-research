import ResidualPinnedBalancedPaddingDecode
import ResidualBinaryJoinedDeniedStarsNative

namespace CanonicalResidual.PinnedBalancedPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourLiteralCollapse
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2450000
attribute [local irreducible] ComputableInPolyTime BinaryJoinedDeniedStars.solve

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev V := encOption B
private abbrev O := encOption F

theorem home_name_poly : ComputableInPolyTime homeName N B :=
  beq (binary_mod' id' (const 16)) (const 0)

theorem home_row_poly : ComputableInPolyTime homeRow R B :=
  allWithInput (encA := L) (encIn := R) (test := fun (_ : Row) l => homeName l.1) id'
    (home_name_poly.comp (snd R L).fst')

private theorem paid_poly : ComputableInPolyTime paid L B := by
  let slot := binary_mod' (fst N B) (const 16)
  let isPrivate := bool_not.comp (home_name_poly.comp (fst N B))
  let value := bool_and' (bool_not.comp (beq slot (const 1))) (bool_not.comp (beq slot (const 2)))
  exact bool_and' isPrivate (beq value (snd N B))

theorem strip_poly : ComputableInPolyTime strip F F := by
  let decode := (binary_div' (fst N B) (const 16)).prod (snd N B)
  exact (map (map decode)).comp (filter home_row_poly)

theorem recover_poly : ComputableInPolyTime recover F O := by
  let hasPaid : ComputableInPolyTime (fun r : Row => r.any paid) R B :=
    anyWithInput (test := fun (_ : Row) l => paid l) id' (paid_poly.comp (snd R L))
  let row := bool_or' home_row_poly hasPaid
  let allRows := allWithInput (test := fun (_ : Rows) r => homeRow r || r.any paid) id' (row.comp (snd F R))
  exact allRows.ite ((optionSome F).comp strip_poly) (const none)

private theorem recover_width {f g : Rows} (hit : recover f = some g) {k : Nat}
    (width : ∀ r ∈ f,r.length ≤ k) : ∀ r ∈ g,r.length ≤ k := by
  unfold recover at hit
  split at hit
  next =>
    injection hit with same
    subst g
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simpa only [Clause.relabel,List.length_map] using width q (List.mem_filter.mp hq).1
  next => contradiction

def tryRecovered (f : Rows) : Option Bool :=
  (recover f).bind BinaryJoinedDeniedStars.solve

private theorem recovered_exact {f : Rows} {b : Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (answer : tryRecovered f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryRecovered at answer
  cases hit : recover f with
  | none => simp [hit] at answer
  | some g =>
    have got : BinaryJoinedDeniedStars.solve g = some b := by simpa only [hit,Option.bind_some] using answer
    refine (BinaryJoinedDeniedStars.solve_exact got).trans ?_
    change ((∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
    rw [and_iff_right (recover_width hit width),and_iff_right width]
    exact (recover_sat hit).symm

def solve (f : Rows) : Option Bool :=
  if narrow f then (tryRecovered f).orElse (fun _ => BinaryJoinedDeniedStars.solve f)
  else BinaryJoinedDeniedStars.solve f

theorem solve_exact {f : Rows} {b : Bool} (answer : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases run : narrow f = true
  · cases out : tryRecovered f with
    | none => exact BinaryJoinedDeniedStars.solve_exact (by simpa only [solve,ite_eq_left run,out,Option.orElse_none] using answer)
    | some c =>
      exact recovered_exact ((narrow_exact f).mp run)
        (out.trans (by simpa only [solve,ite_eq_left run,out,Option.orElse_some] using answer))
  · exact BinaryJoinedDeniedStars.solve_exact (by simpa only [solve,ite_eq_right run] using answer)

theorem solve_retains {f : Rows} {b : Bool} (old : BinaryJoinedDeniedStars.solve f = some b) :
    solve f = some b := by
  by_cases run : narrow f = true
  · cases h : tryRecovered f with
    | none => simpa only [solve,ite_eq_left run,h,Option.orElse_none] using old
    | some c =>
      have now : solve f = some c := by simp only [solve,ite_eq_left run,h,Option.orElse_some]
      have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact now).trans (BinaryJoinedDeniedStars.solve_exact old).symm)
      exact same ▸ now
  · simpa only [solve,ite_eq_right run] using old

attribute [local irreducible] recover in
private theorem try_recovered_poly : ComputableInPolyTime tryRecovered F V := by
  have trial := optionElimWithInput (body := fun (_ : Rows) g => BinaryJoinedDeniedStars.solve g)
    recover_poly (const none) (BinaryJoinedDeniedStars.solve_poly.comp (snd F F))
  exact trial.of_enc_eq (fun f => by unfold tryRecovered; cases recover f <;> rfl)

attribute [local irreducible] narrow tryRecovered in
theorem solve_poly : ComputableInPolyTime solve F V := by
  let old := BinaryJoinedDeniedStars.solve_poly
  let trial := optionElimWithInput (body := fun (_ : Rows) b => some b) try_recovered_poly old
    ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite trial old).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · simp only [ite_true]
      cases tryRecovered f <;> rfl)

#print axioms home_name_poly
#print axioms home_row_poly
#print axioms strip_poly
#print axioms recover_poly
#print axioms solve_exact
#print axioms solve_retains
#print axioms solve_poly

end CanonicalResidual.PinnedBalancedPadding
