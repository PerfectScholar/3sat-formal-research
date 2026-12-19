import ResidualLinearSevenNoUnit
import ResidualSeedDomainImplicationCoverNative

/-! Find every refutation supported on at most seven rows of a linear ternary source. -/
namespace CanonicalResidual.LinearTwoPinMinimum.SevenProbe

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (check_model check_poly)
open SemanticSupport.SignedSaturation (smallRows)

set_option maxHeartbeats 650000

theorem one_triple_conflict {f : Rows} (linear : Linear f)
    (width : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3)
    (few : f.card ≤ 6) (unsat : ¬ Sat f) :
    ∃ s ⊆ f, s.card = 6 ∧ (triples s).card ≤ 1 ∧ ¬ Sat s := by
  obtain ⟨s,inside,bad,deficient⟩ := maximum_deficit_conflict unsat
  have shape : Linear s := fun r hr t ht => linear r (inside hr) t (inside ht)
  have sizes : ∀ r ∈ s, 2 ≤ (support r).card ∧ (support r).card ≤ 3 :=
    fun r hr => width r (inside hr)
  have atMost := (Finset.card_le_card inside).trans few
  have six : s.card = 6 := by
    by_contra short
    exact bad (at_most_five_sat shape sizes (by omega))
  have vars : (alphabet s).card ≤ 5 := by omega
  have count := pair_charge shape sizes
  refine ⟨s,inside,six,?_ ,bad⟩
  by_contra many
  have five : (alphabet s).card = 5 := by
    by_contra different
    have bound := Nat.choose_le_choose 2 (show (alphabet s).card ≤ 4 by omega)
    rw [show (4 : Nat).choose 2 = 6 by decide] at bound
    omega
  rw [five,show (5 : Nat).choose 2 = 10 by decide] at count
  exact bad (two_triples_five_names_sat shape sizes five (by omega))

theorem seven_after_unit {f : CNF Nat} (shape : HornPair.LinearThree f) (few : f.length ≤ 7)
    {u v : Nat} {a b : Bool} (unsat : ¬ (f.restrictList (twoPins u v a b)).Satisfiable) :
    ∃ l : Literal Nat, [l] ∈ f.restrictList (twoPins u v a b) ∧
      ∃ s ⊆ ((f.restrictList (twoPins u v a b)).restrict l.1 l.2).toFinset,
        s.card = 6 ∧ (triples s).card ≤ 1 ∧ ¬ Sat s := by
  obtain ⟨l,unit⟩ := SevenDiagrams.seven_conflict_has_unit shape few u v a b unsat
  let g := f.restrictList (twoPins u v a b)
  let h := g.restrict l.1 l.2
  have rewritePins : f.restrictList ([(u,a),(v,b),l] : Row) = h := rfl
  have strictly := CNF.length_restrict_lt unit List.mem_cons_self
  have first := (CNF.length_restrictList_le f (twoPins u v a b)).trans few
  have cardBound := List.toFinset_card_le h
  change h.length < g.length at strictly
  change g.length ≤ 7 at first
  have no : ¬ Sat h.toFinset := by
    intro yes
    obtain ⟨w,model⟩ := (sat_toFinset h).mp yes
    exact unsat ⟨Function.update w l.1 l.2,by rwa [← CNF.eval_restrict]⟩
  have linear : Linear h.toFinset := by
    rw [← rewritePins]
    exact cofactor_linear shape _
  have sizes (r : Row) (hr : r ∈ h.toFinset) :
      2 ≤ (support r).card ∧ (support r).card ≤ 3 := by
    have live : r ∈ h := List.mem_toFinset.mp hr
    exact ⟨unit_leaves_width_two shape unit live,residual_at_most_three shape (rewritePins.symm ▸ live)⟩
  have bound : h.toFinset.card ≤ 6 := by omega
  exact ⟨l,unit,one_triple_conflict linear sizes bound no⟩

def rowLive (o : GuardImplicationTable.Oracle) (r : Row) : Bool :=
  r.any fun l => ProjectedPins.Shared.check o [l]

theorem rowLive_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (r : Row) :
    rowLive (GuardImplicationTable.build f) r = true ↔
      ∃ a : Nat → Bool, f.eval a = true ∧ r.eval a = true := by
  simp only [rowLive,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,yes⟩
    obtain ⟨a,model,value⟩ := (check_model width [l]).mp yes
    exact ⟨a,model,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,value l List.mem_cons_self⟩⟩
  · rintro ⟨a,model,yes⟩
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact ⟨l,hl,(check_model width [l]).mpr ⟨a,model,by simpa using good⟩⟩

def blocked (f : CNF Nat) : Bool :=
  let o := GuardImplicationTable.build (smallRows f)
  !ProjectedPins.Shared.check o [] || f.any (fun r => 2 < r.length && !rowLive o r)

private theorem frame_width (f : CNF Nat) : ∀ r ∈ smallRows f, r.length ≤ 2 :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

private theorem small_hold {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (smallRows f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1

theorem blocked_sound {f : CNF Nat} (hit : blocked f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have base := small_hold model
  rcases Bool.or_eq_true_iff.mp hit with noBase | noRow
  · have yes := (check_model (frame_width f) []).mpr ⟨a,base,by simp⟩
    simp [yes] at noBase
  · obtain ⟨r,hr,h⟩ := List.any_eq_true.mp noRow
    have off := (Bool.and_eq_true_iff.mp h).2
    have yes := (rowLive_exact (frame_width f) r).mpr ⟨a,base,(CNF.eval_eq_true_iff ..).mp model r hr⟩
    simp [yes] at off

theorem blocked_of_one_wide {f : CNF Nat} {s : Rows} (within : s ⊆ f.toFinset)
    (upper : ∀ r ∈ s,r.length ≤ 3) (exactWidth : ∀ r ∈ s,(support r).card = r.length)
    (few : (triples s).card ≤ 1) (bad : ¬ Sat s) : blocked f = true := by
  classical
  by_contra off
  have openTests : blocked f = false := Bool.eq_false_iff.mpr off
  let o := GuardImplicationTable.build (smallRows f)
  have base : ProjectedPins.Shared.check o [] = true := by
    cases h : ProjectedPins.Shared.check o [] <;> simp_all [blocked,o]
  have wideUnique {r t : Row} (hr : r ∈ s) (ht : t ∈ s) (wr : 2 < r.length)
      (wt : 2 < t.length) : r = t := by
    have first : r ∈ triples s := Finset.mem_filter.mpr ⟨hr,by
      rw [exactWidth r hr]; have := upper r hr; omega⟩
    have second : t ∈ triples s := Finset.mem_filter.mpr ⟨ht,by
      rw [exactWidth t ht]; have := upper t ht; omega⟩
    exact Finset.card_le_one.mp few r first t second
  have inFrame {r : Row} (hr : r ∈ s) (small : r.length ≤ 2) : r ∈ smallRows f :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp (within hr),decide_eq_true small⟩
  apply bad
  by_cases anyWide : ∃ r ∈ s, 2 < r.length
  · obtain ⟨r,hr,wide⟩ := anyWide
    have live : rowLive o r = true := by
      cases h : rowLive o r
      · have blo : blocked f = true := Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
          ⟨r,List.mem_toFinset.mp (within hr),by simp [wide,h,o]⟩))
        exact False.elim (off blo)
      · rfl
    obtain ⟨a,model,paid⟩ := (rowLive_exact (frame_width f) r).mp live
    refine ⟨a,fun t ht => ?_⟩
    by_cases width : 2 < t.length
    · exact wideUnique hr ht wide width ▸ paid
    · exact (CNF.eval_eq_true_iff ..).mp model t (inFrame ht (by omega))
  · obtain ⟨a,model,_⟩ := (check_model (frame_width f) []).mp base
    exact ⟨a,fun r hr => (CNF.eval_eq_true_iff ..).mp model r
      (inFrame hr (by by_contra! h; exact anyWide ⟨r,hr,h⟩))⟩

def testUnit (f : CNF Nat) : Row → Bool
  | [l] => blocked (f.restrict l.1 l.2)
  | _ => false

def refutes (p : CNF Nat × Row) : Bool :=
  let g := p.1.restrictList p.2
  g.any (testUnit g)

private theorem hit_unit {f : CNF Nat} {r : Row} (hit : testUnit f r = true) :
    ∃ l : Literal Nat, r = [l] ∧ blocked (f.restrict l.1 l.2) = true := by
  rcases r with _ | ⟨l,ls⟩
  · simp [testUnit] at hit
  rcases ls with _ | ⟨m,ms⟩
  · exact ⟨l,rfl,hit⟩
  · simp [testUnit] at hit

theorem refutes_sound {f : CNF Nat} {ps : Row} (hit : refutes (f,ps) = true) :
    ¬ (f.restrictList ps).Satisfiable := by
  obtain ⟨r,hr,test⟩ := List.any_eq_true.mp hit
  obtain ⟨l,rfl,blocked⟩ := hit_unit test
  rintro ⟨a,model⟩
  have fixed : a l.1 = l.2 := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using (CNF.eval_eq_true_iff ..).mp model [l] hr
  apply blocked_sound blocked
  refine ⟨a,?_⟩
  rw [CNF.eval_restrict,← fixed,Function.update_eq_self]
  exact model

private theorem restrictList_mono {f g : CNF Nat} (sub : g ⊆ f) (ps : Row) :
    g.restrictList ps ⊆ f.restrictList ps := by
  induction ps generalizing f g with
  | nil => exact sub
  | cons l ls ih =>
    apply ih
    intro r hr
    obtain ⟨s,seen,kept⟩ := CNF.mem_restrict.mp hr
    exact CNF.mem_restrict.mpr ⟨s,sub seen,kept⟩

theorem refutes_of_seven_source {f g : CNF Nat} (shape : HornPair.LinearThree f)
    (sub : g ⊆ f) (few : g.length ≤ 7) {u v : Nat} {a b : Bool}
    (unsat : ¬ (g.restrictList (twoPins u v a b)).Satisfiable) :
    refutes (f,twoPins u v a b) = true := by
  have shapeG : HornPair.LinearThree g :=
    ⟨fun r hr => shape.1 r (sub hr), fun r hr s hs => shape.2 r (sub hr) s (sub hs)⟩
  obtain ⟨l,lHere,s,hs,_,fewWide,bad⟩ := seven_after_unit shapeG few unsat
  have first := restrictList_mono sub (twoPins u v a b)
  have all := restrictList_mono sub ([(u,a),(v,b),l] : Row)
  have final : s ⊆ ((f.restrictList (twoPins u v a b)).restrict l.1 l.2).toFinset :=
    fun r hr => List.mem_toFinset.mpr (all (List.mem_toFinset.mp (hs hr)))
  have source {r : Row} (hr : r ∈ s) :
      r ∈ f.restrictList [(u,a),(v,b),l] := List.mem_toFinset.mp (final hr)
  have exactWidth (r : Row) (hr : r ∈ s) := support_length_of_residual shape (source hr)
  have upper (r : Row) (hr : r ∈ s) : r.length ≤ 3 := (exactWidth r hr) ▸ residual_at_most_three shape (source hr)
  exact List.any_eq_true.mpr ⟨[l],first lHere,blocked_of_one_wide final upper exactWidth fewWide bad⟩

theorem refutes_exact_of_seven {f : CNF Nat} (shape : HornPair.LinearThree f) (few : f.length ≤ 7)
    (u v : Nat) (a b : Bool) :
    refutes (f,twoPins u v a b) = true ↔ ¬ (f.restrictList (twoPins u v a b)).Satisfiable :=
  ⟨refutes_sound,refutes_of_seven_source shape (fun _ h => h) few⟩

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev O := GuardImplicationTable.encOracle
private abbrev F := encPair O C

theorem rowLive_poly :
    ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Row => rowLive p.1 p.2) (encPair O R) B := by
  let h := fst (encPair O R) L
  let args := h.fst'.prod (cons' (snd (encPair O R) L) (const []))
  exact anyWithInput (snd O R) (check_poly.comp args)

attribute [local irreducible] rowLive GuardImplicationTable.build ComputableInPolyTime in
set_option maxHeartbeats 1600000 in
theorem blocked_poly : ComputableInPolyTime blocked C B := by
  let head := fst F R
  let row := snd F R
  let width := unary_lt' (const 2) ((length_list L).comp row)
  let openRow := rowLive_poly.comp (head.fst'.prod row)
  let fails := anyWithInput
    (test := fun (p : GuardImplicationTable.Oracle × CNF Nat) r => 2 < r.length && !rowLive p.1 r)
    (snd O C) (bool_and' width (bool_not.comp openRow))
  let noBase := bool_not.comp (check_poly.comp ((fst O C).prod (const [])))
  let small : ComputableInPolyTime smallRows C C :=
    filter (unary_le' (length_list L) (const 2))
  exact (bool_or' noBase fails).comp ((GuardImplicationTable.build_poly.comp small).prod id')

theorem testUnit_poly :
    ComputableInPolyTime (fun p : CNF Nat × Row => testUnit p.1 p.2) (encPair C R) B := by
  let count := (length_list L).comp (snd C R)
  let singleton := beq count (const (encOut := encUnary) 1)
  let literal := (headD (encA := L) (0,false)).comp (snd C R)
  let tail := blocked_poly.comp (TwoTerminal.restrict_poly.comp ((fst C R).prod literal))
  refine (singleton.ite tail (const false)).of_enc_eq ?_
  rintro ⟨f,_ | ⟨l,_ | ⟨m,ms⟩⟩⟩ <;> rfl

theorem refutes_poly : ComputableInPolyTime refutes (encPair C R) B :=
  (anyWithInput id' testUnit_poly).comp SemanticSupport.FloodClosure.restrictList_poly

end CanonicalResidual.LinearTwoPinMinimum.SevenProbe
