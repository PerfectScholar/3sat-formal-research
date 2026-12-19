import ResidualLinearSevenAnchorGeometry

/-! Enumerate all successful anchored binary consequences before considering pairs of names. -/
namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth ProjectionWidth.RelativeBorder
open PhaseSubclause (removeLiteral)
open LinearPivotUnitBinary (pins incident local_test_exact refutes_imp_body)
open SevenBinary (firstUnit unit_unique)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

set_option maxHeartbeats 800000

private theorem first_unit_exact {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat}
    {a b : Bool} {l : Literal Nat} (unit : [l] ∈ f.restrictList (twoPins u v a b)) :
    firstUnit (f.restrictList (twoPins u v a b)) = some [l] := by
  cases found : firstUnit (f.restrictList (twoPins u v a b)) with
  | none =>
    have rejected := List.find?_eq_none.mp found [l] unit
    simp at rejected
  | some r =>
    have inside := List.mem_of_find?_eq_some found
    have one := List.find?_some (p := fun row : Row => row.length == 1) found
    obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp one)
    have same := unit_unique shape inside unit
    subst m
    rfl

private theorem success_has_unit {f : CNF Nat} {ps : Row} (someHit : SevenBinary.refutes (f,ps) = true) :
    ∃ l : Literal Nat, [l] ∈ f.restrictList ps := by
  let g := f.restrictList ps
  cases picked : firstUnit g with
  | none =>
    change (firstUnit g).elim false (fun r => !BinaryFrame.check (g,[r.headD (0,false)])) = true at someHit
    simp [picked] at someHit
  | some r =>
    have inside := List.mem_of_find?_eq_some picked
    have one := List.find?_some (p := fun row : Row => row.length == 1) picked
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp one)
    exact ⟨l,inside⟩

theorem same_probe {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (inF : r ∈ f)
    {u v : Nat} {a b : Bool} {l : Literal Nat} (inRow : l ∈ r)
    (body : (removeLiteral r l).Perm [(u,!a),(v,!b)]) :
    SevenBinary.refutes (f,twoPins u v a b) = LinearPivotUnitBinary.refutes ((incident (f,r),r),l) := by
  obtain ⟨unit,apart,lU,lV⟩ := unit_of_source shape inF inRow body
  have last : (pins (r,l)).Perm [l,(u,a),(v,b)] := by
    simpa only [pins,List.map_cons,List.map_nil,Unate.flip,Prod.fst,Prod.snd,Bool.not_not] using
      (body.map Unate.flip).cons l
  have moved : (pins (r,l)).Perm [(u,a),(v,b),l] :=
    last.trans (List.perm_middle (l₁ := [(u,a),(v,b)]) (l₂ := [])).symm
  have vars : ([(u,a),(v,b),l].map Prod.fst).Nodup := by simp [apart,lU.symm,lV.symm]
  have equal := restrict_permuted moved ((moved.map Prod.fst).nodup_iff.mpr vars) f
  rw [local_test_exact (fun s hs => (shape.1 s hs).1) inRow]
  change ((firstUnit (f.restrictList (twoPins u v a b))).elim false
    (fun t => !BinaryFrame.check (f.restrictList (twoPins u v a b),[t.headD (0,false)]))) =
      !TwoSAT.solve (HornHull.binaryPart (f.restrictList (pins (r,l))))
  rw [first_unit_exact shape unit,equal]
  rfl

def chosenPivots (p : CNF Nat × Row) : Row :=
  let board := incident p
  p.2.filter fun l => LinearPivotUnitBinary.refutes ((board,p.2),l)

def anchorRows (p : CNF Nat × Row) : CNF Nat :=
  if p.2.length == 3 then (chosenPivots p).map (removeLiteral p.2) else []

def learned (f : CNF Nat) : CNF Nat := f.flatMap fun r => anchorRows (f,r)

def enrich (f : CNF Nat) : CNF Nat := f ++ learned f

theorem learned_exact (f : CNF Nat) (q : Row) :
    q ∈ learned f ↔ ∃ r ∈ f, r.length = 3 ∧ ∃ l ∈ r,
      LinearPivotUnitBinary.refutes ((incident (f,r),r),l) = true ∧ removeLiteral r l = q := by
  rw [learned,List.mem_flatMap]
  apply exists_congr
  intro r
  by_cases width : r.length = 3
  · simp [anchorRows,width,chosenPivots,List.mem_map,List.mem_filter,and_assoc]
  · simp [anchorRows,width]

theorem learned_pair_iff {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat}
    (apart : u ≠ v) (a b : Bool) :
    (∃ q ∈ learned f, q.Perm [(u,!a),(v,!b)]) ↔ SevenBinary.refutes (f,twoPins u v a b) = true := by
  constructor
  · rintro ⟨q,hq,order⟩
    obtain ⟨r,hr,_,l,hl,success,rfl⟩ := (learned_exact f q).mp hq
    rw [same_probe shape hr hl order]
    exact success
  · intro yes
    obtain ⟨l,unit⟩ := success_has_unit yes
    obtain ⟨r,hr,hl,order,_,_⟩ := source_of_unit shape apart unit
    have localSuccess := (same_probe shape hr hl order).symm.trans yes
    exact ⟨removeLiteral r l,(learned_exact f _).mpr ⟨r,hr,(shape.1 r hr).1,l,hl,localSuccess,rfl⟩,order⟩

theorem learns_seven_source {f g : CNF Nat} (shape : HornPair.LinearThree f) (sub : g ⊆ f)
    (few : g.length ≤ 7) {u v : Nat} (apart : u ≠ v) {a b : Bool}
    (unsat : ¬ (g.restrictList (twoPins u v a b)).Satisfiable) :
    ∃ q ∈ learned f, q.Perm [(u,!a),(v,!b)] :=
  (learned_pair_iff shape apart a b).mpr (refutes_of_seven_source shape sub few unsat)

theorem enrich_model (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [enrich,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun h => ⟨h,(CNF.eval_eq_true_iff ..).mpr fun q listed => ?_⟩⟩
  obtain ⟨r,hr,_,l,hl,checked,rfl⟩ := (learned_exact f q).mp listed
  exact refutes_imp_body hr hl checked h

theorem probe_slots (f : CNF Nat) :
    (((f.filter fun r => r.length == 3).map List.length).sum) ≤ 3 * f.length := by
  induction f with
  | nil => simp
  | cons r rs ih =>
    by_cases h : r.length = 3
    · simp [h] at *
      omega
    · simp [h] at *
      omega

theorem learned_count (f : CNF Nat) : (learned f).length ≤ 3 * f.length := by
  unfold learned
  have count (rs : CNF Nat) : (rs.flatMap fun r => anchorRows (f,r)).length ≤ 3 * rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have here : (anchorRows (f,r)).length ≤ 3 := by
        by_cases wide : r.length = 3
        · simpa [anchorRows,wide,chosenPivots] using
            (List.length_filter_le (p := fun l => LinearPivotUnitBinary.refutes ((incident (f,r),r),l)) r).trans wide.le
        · simp [anchorRows,wide]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact count f

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev A := encPair C R

attribute [local irreducible] incident LinearPivotUnitBinary.refutes ComputableInPolyTime in
theorem chosenPivots_poly : ComputableInPolyTime chosenPivots A R := by
  have check : ComputableInPolyTime (fun p : (CNF Nat × Row) × Literal Nat =>
      LinearPivotUnitBinary.refutes ((p.1.1,p.1.2),p.2)) (encPair A L) encBool :=
    LinearPivotUnitBinary.refutes_poly
  let filtered := filterWithInput
    (test := fun p l => LinearPivotUnitBinary.refutes ((p.1,p.2),l)) (snd C R) check
  exact filtered.comp (LinearPivotUnitBinary.incident_poly.prod (snd C R))

attribute [local irreducible] chosenPivots ComputableInPolyTime in
theorem anchorRows_poly : ComputableInPolyTime anchorRows A C := by
  let h := fst A L
  have removal : ComputableInPolyTime (fun p : (CNF Nat × Row) × Literal Nat => removeLiteral p.1.2 p.2)
      (encPair A L) R := Learn.without_poly.comp (h.snd'.prod (snd A L))
  have each := mapWithInput (f := fun p l => removeLiteral p.2 l) chosenPivots_poly removal
  exact (beq ((length_list L).comp (snd C R)) (const (encOut := encUnary) 3)).ite each (const [])

theorem learned_poly : ComputableInPolyTime learned C C :=
  flatMapWithInput (f := fun f r => anchorRows (f,r)) id' anchorRows_poly

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' learned_poly

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors
