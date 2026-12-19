import ResidualConditionalHornGroupedAffineQuotientHeadCover
import ResidualSemanticSupportSignedSaturationSize

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion

open Cslib.Logic.PL Cslib.Complexity
open SemanticSupport.SignedSaturation (wideRows wide_sublist wide_map wide_quotient)
open ParityReach (Edge)
open PinSummary.ClauseHull.Formula (unitPins)

set_option maxRecDepth 19500
set_option maxHeartbeats 5000000

def rank (f : Rows) : Nat := (wideRows f).length

private theorem wide_restrict_sublist {f : Rows} (width : WidthThree f) (v : Nat) (b : Bool) :
    (wideRows (f.restrict v b)).Sublist (wideRows f) := by
  let keep (r : Row) : Bool := decide ((v,b) ∉ r)
  let shorten (r : Row) : Row := r.filter (fun l => decide (l ≠ (v,!b)))
  let survives (r : Row) : Bool := decide (2 < (shorten r).length)
  let kept := (f.filter keep).filter survives
  change (((f.filter keep).map shorten).filter (fun r => decide (2 < r.length))).Sublist (wideRows f)
  rw [List.filter_map]
  change (kept.map shorten).Sublist (wideRows f)
  have sub : kept.Sublist f :=
    (List.filter_sublist (p := survives)).trans (List.filter_sublist (p := keep))
  have preserves : ∀ r ∈ kept, shorten r = r := by
    intro r used
    have large : 2 < (shorten r).length := of_decide_eq_true (List.mem_filter.mp used).2
    have bounded := width r (sub.subset used)
    have fromRow : (shorten r).Sublist r := List.filter_sublist
    exact fromRow.eq_of_length_le (by omega)
  have same : kept.map shorten = kept := by
    calc
      kept.map shorten = kept.map id := List.map_congr_left preserves
      _ = kept := List.map_id _
  have unchanged : wideRows kept = kept := List.filter_eq_self.mpr (fun r used => by
    have large : 2 < (shorten r).length := of_decide_eq_true (List.mem_filter.mp used).2
    rw [preserves r used] at large
    exact decide_eq_true large)
  rw [same,← unchanged]
  exact sub.filter _

theorem wide_restrictList_sublist {f : Rows} (width : WidthThree f) (ps : Row) :
    (wideRows (f.restrictList ps)).Sublist (wideRows f) := by
  induction ps generalizing f with
  | nil => exact List.Sublist.refl _
  | cons l ls ih =>
    rw [CNF.restrictList_cons]
    exact (ih (PairPorts.restrict_width width l.1 l.2)).trans (wide_restrict_sublist width l.1 l.2)

theorem restriction_descends {f : Rows} (width : WidthThree f) {r ps : Row} {l : Lit}
    (wide : r ∈ wideRows f) (name : l ∈ r) (fixed : l.1 ∈ ps.map Prod.fst) :
    rank (f.restrictList ps) < rank f := by
  have sub := wide_restrictList_sublist width ps
  have omitted : r ∉ wideRows (f.restrictList ps) := by
    intro lives
    have row := (List.mem_filter.mp lives).1
    have old : l.1 ∈ (f.restrictList ps).vars := CNF.mem_vars.mpr ⟨r,row,l.2,name⟩
    have found := CNF.vars_restrictList_subset f ps (List.mem_toFinset.mpr old)
    exact (Finset.mem_sdiff.mp found).2 (List.mem_toFinset.mpr fixed)
  have le : rank (f.restrictList ps) ≤ rank f := sub.length_le
  apply Nat.lt_of_le_of_ne le
  intro tied
  have same := sub.eq_of_length_le (Nat.le_of_eq tied.symm)
  exact omitted (same.symm ▸ wide)

private theorem wide_units (ps : Row) : wideRows (unitPins ps) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r used
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
  simp

private theorem wide_seed (f : Rows) : wideRows (binary f) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r used
  have thin : r.length ≤ 2 := of_decide_eq_true (List.mem_filter.mp used).2
  exact fun yes => (Nat.not_lt_of_ge thin) (of_decide_eq_true yes)

private theorem wide_append (f g : Rows) : wideRows (f ++ g) = wideRows f ++ wideRows g :=
  List.filter_append f g

theorem branch_width {f : Rows} (width : WidthThree f) (h : Row) :
    WidthThree (branchRows f h) := by
  intro r used
  rcases List.mem_append.mp used with fullRow | base
  · rcases List.mem_append.mp fullRow with unit | live
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
      simp
    · exact PairPorts.restrict_list_width width _ r live
  · exact Nat.le_trans (of_decide_eq_true (List.mem_filter.mp base).2) (by decide)

theorem branch_descends {f : Rows} (width : WidthThree f) {h : Row} (chosen : h ∈ selected f) :
    rank (branchRows f h) < rank f := by
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp chosen)
  obtain ⟨inside,three⟩ := List.mem_filter.mp used
  have exactSize : r.length = 3 := beq_iff_eq.mp three
  cases r with
  | nil => simp at exactSize
  | cons l ls =>
    let h := (l::ls).take 2
    let ps := pins (layouts f) h
    have occurs : l ∈ h := by simp [h]
    have assigned : flip l ∈ ps :=
      List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map_of_mem occurs))
    have fixed : l.1 ∈ ps.map Prod.fst := by
      change (flip l).1 ∈ ps.map Prod.fst
      exact List.mem_map_of_mem assigned
    have wide : l :: ls ∈ wideRows f :=
      List.mem_filter.mpr ⟨inside,decide_eq_true (by omega)⟩
    have desc := restriction_descends width wide (List.mem_cons_self) fixed
    change rank ((unitPins ps ++ f.restrictList ps) ++ binary f) < rank f
    unfold rank
    rw [wide_append,wide_append,wide_units,wide_seed,List.nil_append,List.append_nil]
    exact desc

theorem rewrite_width {f : Rows} (width : WidthThree f) (tags : List Edge) :
    WidthThree (rewrite f tags) := by
  intro r used
  let restricted := f.restrictList (ComponentCutAffineQuotient.pins tags)
  let links := ComponentCutAffineQuotient.links tags
  have bounded := PairPorts.restrict_list_width width (ComponentCutAffineQuotient.pins tags)
  change r ∈ (HornPair.clean (HornPair.quotientWith restricted links)).dedup at used
  exact HornPair.clean_width _ 3 (HornPair.quotientWith_width restricted links 3 bounded) r (List.mem_dedup.mp used)

theorem rewrite_rank {f : Rows} (width : WidthThree f) (tags : List Edge) :
    rank (rewrite f tags) ≤ rank f := by
  let restricted := f.restrictList (ComponentCutAffineQuotient.pins tags)
  let links := ComponentCutAffineQuotient.links tags
  let quotient := HornPair.quotientWith restricted links
  change rank (HornPair.clean quotient).dedup ≤ rank f
  calc
    rank (HornPair.clean quotient).dedup ≤ rank (HornPair.clean quotient) := wide_sublist (List.dedup_sublist _)
    _ ≤ rank quotient := wide_map _ _ (fun r => (List.dedup_sublist r).length_le)
    _ ≤ rank restricted := wide_quotient restricted links
    _ ≤ rank f := (wide_restrictList_sublist width _).length_le

attribute [local irreducible] branchRows rewrite work evidence in
private theorem rewritten_eq (f : Rows) (h : Row) :
    rewritten f h = rewrite (branchRows f h)
      (evidence (work (AffineCertificate.extract f) (branchRows f h)) (branchRows f h)).2 := by
  unfold rewritten summary
  rfl

attribute [local irreducible] branchRows rewrite work evidence in
theorem child_width {f : Rows} (width : WidthThree f) (h : Row) :
    WidthThree (rewritten f h) := by
  rw [rewritten_eq]
  exact rewrite_width (f := branchRows f h) (branch_width width h) _

attribute [local irreducible] branchRows rewrite work evidence rank in
theorem child_rank_lt {f : Rows} (width : WidthThree f) {h : Row} (chosen : h ∈ selected f) :
    rank (rewritten f h) < rank f := by
  rw [rewritten_eq]
  exact (rewrite_rank (f := branchRows f h) (branch_width width h) _).trans_lt
    (branch_descends width chosen)

private theorem detects_width {ask : Rows → Option Bool} {f : Rows} {b : Bool}
    (hit : HeadCover.attemptWith ask f = some b) : WidthThree f := by
  unfold HeadCover.attemptWith at hit
  split at hit
  next valid => exact fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
  · contradiction

private theorem attempt_sound {ask : Rows → Option Bool} (safe : Sound ask) :
    Sound (HeadCover.attemptWith ask) := by
  intro f b result
  exact (HeadCover.attemptWith_exact safe result).trans (and_iff_right (detects_width result))

def run : Nat → Rows → Option Bool
  | 0 => HeadCover.attemptWith (fun _ => none)
  | n+1 => HeadCover.attemptWith (run n)

private theorem none_sound : Sound (fun _ => none) := by
  intro f b hit
  contradiction

attribute [local irreducible] HeadCover.attemptWith in
theorem run_sound (n : Nat) : Sound (run n) := by
  induction n with
  | zero =>
    change Sound (HeadCover.attemptWith (fun _ => none))
    exact attempt_sound none_sound
  | succ n ih =>
    change Sound (HeadCover.attemptWith (run n))
    exact attempt_sound ih

attribute [local irreducible] HeadCover.attemptWith in
theorem run_exact {n : Nat} {f : Rows} {b : Bool}
    (hit : run n f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases n with
  | zero =>
    change HeadCover.attemptWith (fun _ => none) f = some b at hit
    exact HeadCover.attemptWith_exact none_sound hit
  | succ n =>
    change HeadCover.attemptWith (run n) f = some b at hit
    exact HeadCover.attemptWith_exact (run_sound n) hit

private theorem no_heads_at_zero {f : Rows} (width : WidthThree f) (empty : rank f ≤ 0) :
    selected f = [] := by
  have none : wideRows f = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero empty)
  change ((f.filter fun r => r.length == 3).map (fun r => r.take 2)).dedup = []
  have gone : (f.filter fun r => r.length == 3) = wideRows f := by
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq]
    exact ⟨fun exactSize => decide_eq_true (by omega),fun large =>
      Nat.le_antisymm (width r hr) (of_decide_eq_true large)⟩
  rw [gone,none]
  rfl

private theorem inspect_total_of_child {ask : Rows → Option Bool} {f : Rows} {h : Row}
    (ready : (ask (rewritten f h)).isSome = true) :
    (inspectWith ask (AffineCertificate.extract f) (branchRows f h)).isSome = true := by
  let p := summary (AffineCertificate.extract f) (branchRows f h)
  have childReady : (ask p.2).isSome = true := by
    unfold rewritten at ready
    exact ready
  change ((inspectBoard p).orElse (fun _ => ask p.2)).isSome = true
  cases inspectBoard p
  · exact childReady
  · rfl

attribute [local irreducible] HeadCover.attemptWith inspectWith rewritten rank in
theorem run_total {n : Nat} {f : Rows} (width : WidthThree f) (bound : rank f ≤ n) :
    (run n f).isSome = true := by
  induction n generalizing f with
  | zero =>
    have empty := no_heads_at_zero width bound
    change (HeadCover.attemptWith (fun _ => none) f).isSome = true
    apply HeadCover.attemptWith_total width
    intro _ h used
    rw [empty] at used
    contradiction
  | succ n ih =>
    change (HeadCover.attemptWith (run n) f).isSome = true
    apply HeadCover.attemptWith_total width
    intro _ h chosen
    apply inspect_total_of_child
    apply ih (child_width width h)
    exact Nat.le_of_lt_succ ((child_rank_lt width chosen).trans_le bound)

def solve (f : Rows) : Bool := (run (rank f) f).getD false

attribute [local irreducible] run rank in
theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := by
  unfold solve
  cases hit : run (rank f) f with
  | none =>
    refine iff_of_false Bool.false_ne_true ?_
    intro valid
    have ready := run_total valid.1 (Nat.le_refl _)
    simp [hit] at ready
  | some b => exact run_exact hit

#print axioms wide_restrictList_sublist
#print axioms restriction_descends
#print axioms branch_descends
#print axioms rewrite_rank
#print axioms child_width
#print axioms child_rank_lt
#print axioms run_sound
#print axioms run_total
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion
