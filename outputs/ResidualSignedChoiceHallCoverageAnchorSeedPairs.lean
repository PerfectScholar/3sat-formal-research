import ResidualSignedChoiceHallCoverageAnchorSharedBarrier

/-! Two-pivot phases can start only at a row falsified in both of the pinned positions. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000

private theorem untouched {r : Clause Nat} {l : Literal Nat} (missing : l ∉ r) :
    r.filter (fun p => decide (p ≠ l)) = r := by
  apply List.filter_eq_self.mpr
  intro p used
  exact decide_eq_true (fun same => missing (same ▸ used))

theorem restrict_two_no_seed {f : CNF Nat} (shape : ∀ r ∈ f, 3 ≤ r.length ∧ r.Nodup)
    (u v : Nat) (a b : Bool)
    (noPair : ∀ r ∈ f, (u,!a) ∈ r → (v,!b) ∉ r) :
    ∀ r ∈ (f.restrict u a).restrict v b, 2 ≤ r.length ∧ r.Nodup := by
  intro r used
  obtain ⟨mid,midUsed,notSatisfied,second⟩ := CNF.mem_restrict.mp used
  obtain ⟨src,srcUsed,_,first⟩ := CNF.mem_restrict.mp midUsed
  by_cases touches : (u,!a) ∈ src
  · have midIn : mid ⊆ src := by
      rw [← first]
      exact List.filter_sublist.subset
    have noSecond : (v,!b) ∉ mid := fun hit => noPair src srcUsed touches (midIn hit)
    rw [← second,untouched noSecond]
    exact restrict_keeps_two shape u a mid midUsed
  · have original : mid = src := first.symm.trans (untouched touches)
    have inF : mid ∈ f := original.symm ▸ srcUsed
    exact restrict_keeps_two shape v b r (CNF.mem_restrict.mpr ⟨mid,inF,notSatisfied,second⟩)

theorem two_phase_empty_off_pairs {f : CNF Nat} (shape : ∀ r ∈ f, 3 ≤ r.length ∧ r.Nodup)
    (u v : Nat) (a b : Bool) (noPair : ∀ r ∈ f, (u,!a) ∈ r → (v,!b) ∉ r)
    (letters : Clause Nat) :
    collect ((f.restrict u a).restrict v b,letters) = [] :=
  collect_empty_without_units (restrict_two_no_seed shape u v a b noPair)

theorem unit_from_two_falsified {f : CNF Nat} {u v w : Nat} {a b c : Bool}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (row : [(u,a),(v,b),(w,c)] ∈ f) :
    [(w,c)] ∈ (f.restrict u (!a)).restrict v (!b) := by
  have first : [(v,b),(w,c)] ∈ f.restrict u (!a) := by
    apply CNF.mem_restrict.mpr
    refine ⟨[(u,a),(v,b),(w,c)],row,?_,?_⟩
    · cases a <;> simp [uv,uw]
    · simp [Ne.symm uv,Ne.symm uw]
  apply CNF.mem_restrict.mpr
  refine ⟨[(v,b),(w,c)],first,?_,?_⟩
  · cases b <;> simp [vw]
  · simp [Ne.symm vw]

theorem first_round_seed {f : CNF Nat} {u v w : Nat} {a b c : Bool}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (row : [(u,a),(v,b),(w,c)] ∈ f)
    {letters : Clause Nat} (letter : (w,c) ∈ letters) :
    (w,c) ∈ step (((f.restrict u (!a)).restrict v (!b),letters),[]) := by
  apply List.mem_filter.mpr
  refine ⟨letter,?_⟩
  change (([] : Clause Nat).contains (w,c) ||
    ((f.restrict u (!a)).restrict v (!b)).any (enables [] (w,c))) = true
  simp only [List.contains_nil,Bool.false_or]
  exact List.any_eq_true.mpr ⟨[(w,c)],unit_from_two_falsified uv uw vw row,by simp [enables]⟩

abbrev SeedPair := Literal Nat × Literal Nat

def canonicalSeed (p : SeedPair) : SeedPair := if p.1.1 < p.2.1 then p else (p.2,p.1)

private theorem canonical_swap {x y : Literal Nat} (different : x.1 ≠ y.1) :
    canonicalSeed (y,x) = canonicalSeed (x,y) := by
  rcases Nat.lt_or_gt_of_ne different with order | order
  · simp [canonicalSeed,order,Nat.not_lt_of_gt order]
  · simp [canonicalSeed,order,Nat.not_lt_of_gt order]

def rowSeeds : Clause Nat → List SeedPair
  | [a,b,c] => [canonicalSeed (a,b),canonicalSeed (a,c),canonicalSeed (b,c)]
  | _ => []

theorem row_seeds_cover {r : Clause Nat} (width : r.length = 3)
    {x y : Literal Nat} (first : x ∈ r) (second : y ∈ r) (different : x.1 ≠ y.1) :
    canonicalSeed (x,y) ∈ rowSeeds r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp at width
  · simp at width
  · simp at width
  have nil : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
  subst rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
  rcases first with rfl | rfl | rfl <;> rcases second with rfl | rfl | rfl
  all_goals try exact (different rfl).elim
  all_goals simp [rowSeeds,canonical_swap different]

def seeds (f : CNF Nat) : List SeedPair := (f.flatMap rowSeeds).dedup

theorem seeds_cover {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (width : r.length = 3)
    {x y : Literal Nat} (first : x ∈ r) (second : y ∈ r) (different : x.1 ≠ y.1) :
    canonicalSeed (x,y) ∈ seeds f :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,used,row_seeds_cover width first second different⟩)

theorem skipped_context_empty {f : CNF Nat} (shape : ∀ r ∈ f,r.length = 3 ∧ r.Nodup)
    {u v : Nat} (distinct : u ≠ v) (a b : Bool) (letters : Clause Nat)
    (absent : canonicalSeed ((u,!a),(v,!b)) ∉ seeds f) :
    collect ((f.restrict u a).restrict v b,letters) = [] := by
  refine two_phase_empty_off_pairs (fun r used => ⟨(shape r used).1.ge,(shape r used).2⟩) u v a b ?_ letters
  intro r used left right
  exact absent (seeds_cover used (shape r used).1 left right distinct)

theorem seeds_count_le (f : CNF Nat) : (seeds f).length ≤ 3 * f.length := by
  have perRow (r : Clause Nat) : (rowSeeds r).length ≤ 3 := by
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp [rowSeeds]
  have total : (f.flatMap rowSeeds).length ≤ 3 * f.length := by
    induction f with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have one := perRow r
      omega
  exact (List.dedup_sublist _).length_le.trans total

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair L L
private abbrev SS := encList S

private theorem canonicalSeed_poly : ComputableInPolyTime canonicalSeed S S := by
  let l := fst L L
  let r := snd L L
  have branch := (binary_lt' l.fst' r.fst').ite id' (r.prod l)
  exact branch.of_enc_eq (fun p => by by_cases order : p.1.1 < p.2.1 <;> simp [canonicalSeed,order])

theorem rowSeeds_poly : ComputableInPolyTime rowSeeds R SS := by
  let x := listGetD_binary (encA := L) (encL := R) (0,false) id' (const 0)
  let y := listGetD_binary (encA := L) (encL := R) (0,false) id' (const 1)
  let z := listGetD_binary (encA := L) (encL := R) (0,false) id' (const 2)
  have made := cons' (canonicalSeed_poly.comp (x.prod y))
    (cons' (canonicalSeed_poly.comp (x.prod z))
      (cons' (canonicalSeed_poly.comp (y.prod z)) (const [])))
  have run := (beq (length_list L) (const 3)).ite made (const [])
  exact run.of_enc_eq (fun r => by
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> rfl)

theorem seeds_poly : ComputableInPolyTime seeds encCNF SS :=
  (AutarkyProfile.dedup_poly S).comp
    (flatMapWithInput (f := fun (_ : CNF Nat) r => rowSeeds r) id' (rowSeeds_poly.comp (snd encCNF R)))

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases
