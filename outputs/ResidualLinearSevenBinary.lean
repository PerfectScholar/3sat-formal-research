import ResidualLinearSixOneWideMasks
import ResidualLinearSevenProbe
import ResidualLinearTwoPinBinaryFrame
import ResidualProbeLinearSeedSchedule

namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset DistinctSupports
open SemanticSupport.SignedSaturation (smallRows)
open SevenDiagrams (sat_of_mask_cover one_wide_five_names_live)
open Probe.SupportClosure.LinearSeeds (restrictList_mono)

set_option maxHeartbeats 700000

theorem one_triple_five_names_sat {f : Rows} (linear : Linear f)
    (width : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3)
    (six : f.card = 6) (names : (alphabet f).card = 5) (one : (triples f).card = 1) : Sat f := by
  have degree (v : Nat) : ((binaries f).filter fun r => v ∈ support r).card ≤ 6 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans six.le)
  apply sat_of_mask_cover linear width (by omega) degree
  intro s size proper pairing tri _
  exact one_wide_five_names_live (size.trans six)
    (fun m hm => by simpa [names] using proper m hm) pairing (tri.trans one)

theorem six_binary_conflict {f : Rows} (linear : Linear f)
    (width : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3)
    (few : f.card ≤ 6) (unsat : ¬ Sat f) :
    ∃ s ⊆ f, s.card = 6 ∧ (∀ r ∈ s,(support r).card = 2) ∧ ¬ Sat s := by
  obtain ⟨s,inside,six,atMostOne,bad⟩ := SevenProbe.one_triple_conflict linear width few unsat
  have shape : Linear s := fun r hr t ht => linear r (inside hr) t (inside ht)
  have sizes : ∀ r ∈ s, 2 ≤ (support r).card ∧ (support r).card ≤ 3 :=
    fun r hr => width r (inside hr)
  have fewerNames : (alphabet s).card < 6 := by
    obtain ⟨t,sub,no,fewerVars⟩ := maximum_deficit_conflict bad
    have upper := Finset.card_le_card sub
    have whole : t = s := Finset.eq_of_subset_of_card_le sub (by
      by_contra fewT
      exact no (at_most_five_sat (fun r hr u hu => shape r (sub hr) u (sub hu))
        (fun r hr => sizes r (sub hr)) (by omega)))
    simpa only [whole,six] using fewerVars
  have noTriple : (triples s).card = 0 := by
    by_contra has
    have one : (triples s).card = 1 := by omega
    have charged := pair_charge shape sizes
    have five : (alphabet s).card = 5 := by
      by_contra notFive
      have small := Nat.choose_le_choose 2 (show (alphabet s).card ≤ 4 by omega)
      rw [show (4 : Nat).choose 2 = 6 by decide] at small
      omega
    exact bad (one_triple_five_names_sat shape sizes six five one)
  refine ⟨s,inside,six,fun r hr => ?_,bad⟩
  have bounds := sizes r hr
  by_contra notTwo
  have hit : r ∈ triples s := Finset.mem_filter.mpr ⟨hr,by omega⟩
  exact (Finset.notMem_empty r) (Finset.card_eq_zero.mp noTriple ▸ hit)

theorem seven_after_unit_binary {f : CNF Nat} (shape : HornPair.LinearThree f) (few : f.length ≤ 7)
    {u v : Nat} {a b : Bool} (unsat : ¬ (f.restrictList (twoPins u v a b)).Satisfiable) :
    ∃ l : Literal Nat, [l] ∈ f.restrictList (twoPins u v a b) ∧
      ∃ s ⊆ ((f.restrictList (twoPins u v a b)).restrict l.1 l.2).toFinset,
        s.card = 6 ∧ (∀ r ∈ s,r.length = 2) ∧ ¬ Sat s := by
  obtain ⟨l,unit,s,sub,six,_,bad⟩ := SevenProbe.seven_after_unit shape few unsat
  let ps : Row := [(u,a),(v,b),l]
  have seen {r : Row} (hr : r ∈ s) : r ∈ f.restrictList ps := List.mem_toFinset.mp (sub hr)
  have linear : Linear s := fun r hr t ht => cofactor_linear shape ps r
    (List.mem_toFinset.mpr (seen hr)) t (List.mem_toFinset.mpr (seen ht))
  have width (r : Row) (hr : r ∈ s) : 2 ≤ (support r).card ∧ (support r).card ≤ 3 :=
    ⟨unit_leaves_width_two shape unit (List.mem_toFinset.mp (sub hr)),residual_at_most_three shape (seen hr)⟩
  obtain ⟨t,ht,cardT,binary,no⟩ := six_binary_conflict linear width six.le bad
  refine ⟨l,unit,t,ht.trans sub,cardT,fun r hr => ?_,no⟩
  exact (support_length_of_residual shape (seen (ht hr))).symm.trans (binary r hr)

theorem unit_unique {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat} {a b : Bool}
    {l m : Literal Nat} (first : [l] ∈ f.restrictList (twoPins u v a b))
    (second : [m] ∈ f.restrictList (twoPins u v a b)) : l = m := by
  by_contra different
  let d : Row := [m].filter fun t => decide (t ≠ l.negate)
  have alive : d ∈ (f.restrictList (twoPins u v a b)).restrict l.1 l.2 :=
    CNF.mem_restrict.mpr ⟨[m],second,by simpa using different,rfl⟩
  have two := unit_leaves_width_two shape first alive
  have names : (support d).card ≤ d.length := by
    simpa only [support,List.length_map] using List.toFinset_card_le (d.map Prod.fst)
  have small : d.length ≤ 1 := List.length_filter_le ..
  omega

def firstUnit (f : CNF Nat) : Option Row := f.find? fun r => r.length == 1

def refutes (p : CNF Nat × Row) : Bool :=
  let g := p.1.restrictList p.2
  (firstUnit g).elim false fun r => !BinaryFrame.check (g,[r.headD (0,false)])

private theorem firstUnit_found {f : CNF Nat} {r : Row} (found : firstUnit f = some r) :
    r ∈ f ∧ ∃ l : Literal Nat, r = [l] :=
  ⟨List.mem_of_find?_eq_some found,List.length_eq_one_iff.mp
    (beq_iff_eq.mp (List.find?_some (p := fun q : Row => q.length == 1) found))⟩

theorem refutes_sound {f : CNF Nat} {ps : Row} (hit : refutes (f,ps) = true) :
    ¬ (f.restrictList ps).Satisfiable := by
  change (firstUnit (f.restrictList ps)).elim false
    (fun r => !BinaryFrame.check (f.restrictList ps,[r.headD (0,false)])) = true at hit
  generalize hfirst : firstUnit (f.restrictList ps) = first at hit
  cases first with
  | none => simp at hit
  | some r =>
    obtain ⟨used,l,rfl⟩ := firstUnit_found hfirst
    have fails : BinaryFrame.check (f.restrictList ps,[l]) = false := by simpa using hit
    rintro ⟨a,model⟩
    have value : a l.1 = l.2 := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using (CNF.eval_eq_true_iff ..).mp model [l] used
    apply BinaryFrame.check_false_sound fails
    refine ⟨a,?_⟩
    rw [CNF.restrictList_cons,CNF.restrictList_nil,CNF.eval_restrict,← value,Function.update_eq_self]
    exact model

theorem refutes_of_seven_source {f g : CNF Nat} (shape : HornPair.LinearThree f)
    (sub : g ⊆ f) (few : g.length ≤ 7) {u v : Nat} {a b : Bool}
    (unsat : ¬ (g.restrictList (twoPins u v a b)).Satisfiable) :
    refutes (f,twoPins u v a b) = true := by
  have shapeG : HornPair.LinearThree g :=
    ⟨fun r hr => shape.1 r (sub hr),fun r hr t ht => shape.2 r (sub hr) t (sub ht)⟩
  obtain ⟨l,unit,s,hs,_,width,bad⟩ := seven_after_unit_binary shapeG few unsat
  let ps := twoPins u v a b
  let frame := BinaryFrame.kept (f.restrictList ps) [l]
  have contains (r : Row) (hr : r ∈ s) : r ∈ frame :=
    List.mem_filter.mpr ⟨restrictList_mono sub [(u,a),(v,b),l] (List.mem_toFinset.mp (hs hr)),
      decide_eq_true (by rw [width r hr])⟩
  have noFrame : ¬ frame.Satisfiable := by
    rintro ⟨a,model⟩
    exact bad ⟨a,fun r hr => (CNF.eval_eq_true_iff ..).mp model r (contains r hr)⟩
  have noCheck : BinaryFrame.check (f.restrictList ps,[l]) = false :=
    Bool.eq_false_iff.mpr (fun yes => noFrame ((BinaryFrame.check_exact ..).mp yes))
  have globalUnit := restrictList_mono sub ps unit
  cases pick : firstUnit (f.restrictList ps) with
  | none =>
    have reject := List.find?_eq_none.mp pick [l] globalUnit
    simp at reject
  | some r =>
    obtain ⟨used,m,rfl⟩ := firstUnit_found pick
    have equal := unit_unique shape used globalUnit
    subst m
    unfold refutes
    change (firstUnit (f.restrictList ps)).elim false
      (fun r => !BinaryFrame.check (f.restrictList ps,[r.headD (0,false)])) = true
    simp [pick,noCheck]

theorem refutes_exact_of_seven {f : CNF Nat} (shape : HornPair.LinearThree f) (few : f.length ≤ 7)
    (u v : Nat) (a b : Bool) :
    refutes (f,twoPins u v a b) = true ↔ ¬ (f.restrictList (twoPins u v a b)).Satisfiable :=
  ⟨refutes_sound,refutes_of_seven_source shape (fun _ used => used) few⟩

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool

theorem firstUnit_poly : ComputableInPolyTime firstUnit C (encOption R) := by
  let length : ComputableInPolyTime (fun p : CNF Nat × Row => p.2.length) (encPair C R) encUnary :=
    (length_list L).comp (snd C R)
  exact findWithInput (test := fun (_ : CNF Nat) r => r.length == 1) (id' (encIn := C))
    (beq length (const (encOut := encUnary) 1))

attribute [local irreducible] BinaryFrame.check firstUnit ComputableInPolyTime in
set_option maxHeartbeats 1350000 in
theorem refutes_poly : ComputableInPolyTime refutes (encPair C R) B := by
  let head : ComputableInPolyTime (fun p : CNF Nat × Row => p.2.headD (0,false)) (encPair C R) L :=
    (headD (encA := L) (0,false)).comp (snd C R)
  let query : ComputableInPolyTime (fun p : CNF Nat × Row => (p.1,[p.2.headD (0,false)]))
      (encPair C R) (encPair C R) :=
    (fst C R).prod (cons' head (const []))
  have test : ComputableInPolyTime (fun p : CNF Nat × Row => !BinaryFrame.check (p.1,[p.2.headD (0,false)]))
      (encPair C R) B :=
    bool_not.comp (BinaryFrame.check_poly.comp query)
  have run : ComputableInPolyTime
      (fun g : CNF Nat => (firstUnit g).elim false fun r => !BinaryFrame.check (g,[r.headD (0,false)])) C B :=
    optionElimWithInput (body := fun (g : CNF Nat) r => !BinaryFrame.check (g,[r.headD (0,false)]))
      firstUnit_poly (const false) test
  exact run.comp SemanticSupport.FloodClosure.restrictList_poly

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary
