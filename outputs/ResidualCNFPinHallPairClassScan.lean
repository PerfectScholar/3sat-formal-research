import ResidualCNFPinHallPairClasses

/-! One baseline computation suffices for a scan of the class representatives. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (encVertex encInstance)
open ChoiceCapacity.Transversal (encOptionLabel)
open ChoiceCapacity.HallCore (SingleFree)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev A := encPair encCNF Ns

theorem deficit_poly : ComputableInPolyTime deficit A U := by
  let rows := (fst (encInstance encVertex) (encList encOptionLabel)).fst'
  have limit := (length_list (encList encVertex)).comp rows
  have measure := ChoiceCapacity.Transversal.Deficit.measure_query_poly.comp (id'.prod limit)
  exact (optionGetDWithInput measure (const 0)).comp encode_poly

abbrev PairParameter := (Problem × Nat) × Nat
abbrev RepresentativeQuery := Problem × (Nat × List Nat)

def pairTest (p : PairParameter) (y : Nat) : Bool :=
  (p.2 == y) || (deficit (p.1.1.1,p.2 :: y :: p.1.1.2) != p.1.2)

def preparePair (q : RepresentativeQuery) : PairParameter :=
  ((q.1,deficit q.1),q.2.1)

def findRepresentative (q : RepresentativeQuery) : Option Nat :=
  q.2.2.find? (pairTest (preparePair q))

theorem pairTest_exact (p : Problem) (x y : SingleFreeName p.1 p.2.toFinset) :
    pairTest ((p,deficit p),x.val) y.val = true ↔ sameClass p.1 p.2.toFinset x y := by
  have base := reservedDeficit_list p.1 p.2
  have added := reservedDeficit_list p.1 (x.val :: y.val :: p.2)
  simp only [List.toFinset_cons] at added
  have bound := (ChoiceCapacity.HallCore.pair_loss_at_most_one
    (reservedDeficit_insert p.1) y.property (x := x.val)).1
  change _ ↔ x.val = y.val ∨ reservedDeficit p.1 p.2.toFinset <
    reservedDeficit p.1 (insert x.val (insert y.val p.2.toFinset))
  simp only [pairTest,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  rw [base,added] at bound
  change (deficit p : Int) ≤ (deficit (p.1,x.val :: y.val :: p.2) : Int) at bound
  have increase : deficit (p.1,x.val :: y.val :: p.2) ≠ deficit p ↔
      (deficit p : Int) < (deficit (p.1,x.val :: y.val :: p.2) : Int) := by omega
  rw [base,added,increase]

theorem findRepresentative_hit (p : Problem) (x : SingleFreeName p.1 p.2.toFinset)
    (reps : List Nat) {r : Nat} (hit : findRepresentative (p,(x.val,reps)) = some r)
    (free : ∀ y ∈ reps, SingleFree (reservedDeficit p.1) p.2.toFinset y) :
    ∃ hr : r ∈ reps, sameClass p.1 p.2.toFinset x ⟨r,free _ hr⟩ := by
  change reps.find? (pairTest ((p,deficit p),x.val)) = some r at hit
  have inReps := List.mem_of_find?_eq_some hit
  exact ⟨inReps,(pairTest_exact p x ⟨r,free _ inReps⟩).mp (List.find?_some hit)⟩

theorem findRepresentative_miss (p : Problem) (x : SingleFreeName p.1 p.2.toFinset)
    (reps : List Nat) (miss : findRepresentative (p,(x.val,reps)) = none)
    (y : SingleFreeName p.1 p.2.toFinset)
    (covered : ∃ r : SingleFreeName p.1 p.2.toFinset, r.val ∈ reps ∧
      sameClass p.1 p.2.toFinset r y) : ¬ sameClass p.1 p.2.toFinset x y := by
  obtain ⟨r,listed,represents⟩ := covered
  change reps.find? (pairTest ((p,deficit p),x.val)) = none at miss
  intro related
  have query := (representative_test _ _ represents).mp related
  exact (List.find?_eq_none.mp miss r.val listed) ((pairTest_exact p x r).mpr query)

private abbrev P := encPair (encPair A U) N
private abbrev S := encPair A (encPair N Ns)

theorem pairTest_poly : ComputableInPolyTime (fun p : PairParameter × Nat => pairTest p.1 p.2)
    (encPair P N) encBool := by
  let data := fst P N
  let f := data.fst'.fst'.fst'
  let reserved := data.fst'.fst'.snd'
  let old := data.fst'.snd'
  let x := data.snd'
  let y := snd P N
  let names := cons' x (cons' y reserved)
  let loss := bool_not.comp (beq (deficit_poly.comp (f.prod names)) old)
  exact bool_or' (beq x y) loss

theorem findRepresentative_poly :
    ComputableInPolyTime findRepresentative S (encOption N) := by
  let problem := fst A (encPair N Ns)
  let args := snd A (encPair N Ns)
  have prepare := (problem.prod (deficit_poly.comp problem)).prod args.fst'
  exact findWith (test := fun p : PairParameter × Nat => pairTest p.1 p.2)
    pairTest_poly prepare args.snd'

#print axioms pairTest_exact
#print axioms findRepresentative_hit
#print axioms findRepresentative_miss
#print axioms findRepresentative_poly

end CanonicalResidual.CNFPinHall
