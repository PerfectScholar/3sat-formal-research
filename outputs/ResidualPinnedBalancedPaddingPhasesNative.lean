import ResidualPinnedBalancedPaddingPhaseBounds

namespace CanonicalResidual.PinnedBalancedPadding.Phases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourLiteralCollapse
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime PinnedBalancedPadding.solve

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encOption F
private abbrev V := encOption B

private theorem rename_poly :
    ComputableInPolyTime (SignedPropagationSubstitution.rename scheme) L L := by
  let slot := binary_mod' (fst N B) (const 16)
  let sign := snd N B
  let bit := bool_and' (bool_not.comp (beq slot (const 1))) (bool_not.comp (beq slot (const 2)))
  exact (binary_div' (fst N B) (const 16)).prod (bit.ite (bool_not.comp sign) sign)

private theorem private_rows_poly : ComputableInPolyTime privateRows F F := by
  let privateLit := bool_not.comp (home_name_poly.comp (fst N B))
  let mixed := filter (bool_not.comp home_row_poly)
  exact (map (filter privateLit)).comp mixed

theorem board_poly : ComputableInPolyTime board F F := by
  let rewriteRows := map (map rename_poly)
  let discard := filter (bool_not.comp HornPair.tautology_poly)
  exact HornPair.clean_poly.comp (discard.comp (rewriteRows.comp private_rows_poly))

private theorem thin_poly : ComputableInPolyTime thin F B := by
  let localCheck := unary_le' (length_list L) (const (encOut := U) 2)
  exact allWithInput (test := fun (_ : Rows) r => decide (r.length ≤ 2)) id'
    (localCheck.comp (snd F R))

theorem check_poly : ComputableInPolyTime check F B :=
  thin_poly.ite TwoSAT.computableInPolyTime_solve (beq PinnedBalancedPadding.solve_poly (const (some true)))

theorem recover_poly : ComputableInPolyTime recover F O :=
  (check_poly.comp board_poly).ite ((optionSome F).comp strip_poly) (const none)

private theorem strip_width {f : Rows} {k : Nat} (width : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ strip f,r.length ≤ k := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simpa only [Clause.relabel,List.length_map] using width q (List.mem_filter.mp hq).1

def tryLift (f : Rows) : Option Bool :=
  if narrow f then (recover f).bind PinnedBalancedPadding.solve else none

private theorem try_lift_exact {f : Rows} {b : Bool} (answer : tryLift f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryLift at answer
  split at answer
  next yes =>
    cases hit : recover f with
    | none => simp [hit] at answer
    | some g =>
      have got : PinnedBalancedPadding.solve g = some b := by simpa only [hit,Option.bind_some] using answer
      have width := (narrow_exact f).mp yes
      have reduced : ∀ r ∈ g,r.length ≤ 3 := by
        unfold recover at hit
        split at hit
        next =>
          injection hit with eq
          subst g
          exact strip_width width
        next => contradiction
      refine (PinnedBalancedPadding.solve_exact got).trans ?_
      change ((∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rw [and_iff_right reduced,and_iff_right width]
      exact (recover_sat hit).symm
  next => contradiction

def solve (f : Rows) : Option Bool :=
  (PinnedBalancedPadding.solve f).orElse (fun _ => tryLift f)

theorem solve_exact {f : Rows} {b : Bool} (answer : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases h : PinnedBalancedPadding.solve f with
  | none => exact try_lift_exact (by simpa only [solve,h,Option.orElse_none] using answer)
  | some c =>
    exact PinnedBalancedPadding.solve_exact
      (h.trans (by simpa only [solve,h,Option.orElse_some] using answer))

theorem solve_retains {f : Rows} {b : Bool} (old : PinnedBalancedPadding.solve f = some b) :
    solve f = some b := by simp only [solve,old,Option.orElse_some]

attribute [local irreducible] recover narrow in
private theorem try_lift_poly : ComputableInPolyTime tryLift F V := by
  let trial := optionElimWithInput (body := fun (_ : Rows) g => PinnedBalancedPadding.solve g)
    recover_poly (const none) (PinnedBalancedPadding.solve_poly.comp (snd F F))
  exact (narrow_poly.ite trial (const none)).of_enc_eq (fun f => by
    unfold tryLift
    cases narrow f
    · rfl
    · simp only [ite_true]
      cases recover f <;> rfl)

attribute [local irreducible] tryLift in
theorem solve_poly : ComputableInPolyTime solve F V := by
  exact (optionElimWithInput (body := fun (_ : Rows) b => some b) PinnedBalancedPadding.solve_poly try_lift_poly
      ((optionSome B).comp (snd F B))).of_enc_eq (fun f => by
    unfold solve
    cases PinnedBalancedPadding.solve f <;> rfl)

private theorem proper_poly : ComputableInPolyTime proper F B := by
  let len := length_list L
  let positive := unary_lt' (const (encOut := U) 0) len
  let small := unary_le' len (const (encOut := U) 3)
  have row : ComputableInPolyTime (fun r : Row => decide (r ≠ [] ∧ r.length ≤ 3)) R B :=
    (bool_and' positive small).of_enc_eq (fun r => by cases r <;> rfl)
  exact allWithInput (test := fun (_ : Rows) r => decide (r ≠ [] ∧ r.length ≤ 3)) id' (row.comp (snd F R))

theorem hard_input_poly : ComputableInPolyTime hardInput F F := by
  let name : ComputableInPolyTime privateName N N := binary_add' (binary_mul' (const 16) id') (const 1)
  let lit := (name.comp (fst N B)).prod (snd N B)
  exact proper_poly.ite (map (map lit)) (const opposing)

def CanLift : Set Rows := {f | ∃ p : Nat → Bool,Certifies f p}

theorem unrestricted_phase_npHard : NPHard F CanLift :=
  ThreeSAT_npHard.trans ⟨hardInput,hard_input_poly,fun f =>
    (hard_phase_exact f).symm.trans (exists_congr (board_exact (hardInput f)))⟩

theorem P_eq_NP_of_unrestricted_certificate (test : Rows → Bool)
    (fast : ComputableInPolyTime test F B)
    (yes : ∀ f, test f = true ↔ f ∈ CanLift)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => test (hardInput f))
    (fast.comp hard_input_poly) _ enc
  intro f
  exact (yes _).trans ((exists_congr (board_exact (hardInput f))).symm.trans (hard_phase_exact f))

#print axioms board_poly
#print axioms check_poly
#print axioms recover_poly
#print axioms solve_exact
#print axioms solve_retains
#print axioms solve_poly
#print axioms hard_input_poly
#print axioms unrestricted_phase_npHard
#print axioms P_eq_NP_of_unrestricted_certificate

end CanonicalResidual.PinnedBalancedPadding.Phases
