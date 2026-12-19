import ResidualColourPairSignedLayered

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Realize.Layered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Word (d : Nat) := Fin (d+1) → Bool

def missing {d : Nat} (w : Word d) : Finset Nat :=
  insert left (insert right (Finset.univ.image fun i : Fin (d+1) => point i (w i)))

def baseline {d : Nat} (w : Word d) (v : Nat) : Bool := !decide (v ∈ missing w)

def addOne {d : Nat} (w : Word d) (v x : Nat) : Bool := if x = v then true else baseline w x

theorem missing_exact {d : Nat} (w : Word d) (v : Nat) :
    v ∈ missing w ↔ v = left ∨ v = right ∨ ∃ i : Fin (d+1), v = point i (w i) := by
  simp only [missing,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  simp [eq_comm]

theorem missing_card {d : Nat} (w : Word d) : (missing w).card = d+3 := by
  let zs := Finset.univ.image fun i : Fin (d+1) => point i (w i)
  have rightNew : right ∉ zs := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact point_ne_right i (w i) eq
  have leftNew : left ∉ insert right zs := by
    intro h
    rcases Finset.mem_insert.mp h with same | prior
    · exact left_ne_right same
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp prior
      exact point_ne_left i (w i) eq
  have oneToOne : Function.Injective (fun i : Fin (d+1) => point i (w i)) :=
    fun _ _ h => Fin.ext (point_injective h).1
  change (insert left (insert right zs)).card = _
  rw [Finset.card_insert_of_notMem leftNew,Finset.card_insert_of_notMem rightNew]
  simp [zs,Finset.card_image_of_injective _ oneToOne]

theorem baseline_false {d : Nat} (w : Word d) (v : Nat) :
    baseline w v = false ↔ v ∈ missing w := by simp [baseline]

theorem baseline_true {d : Nat} (w : Word d) (v : Nat) :
    baseline w v = true ↔ v ∉ missing w := by simp [baseline]

theorem left_missing {d : Nat} (w : Word d) : left ∈ missing w := (missing_exact ..).mpr (.inl rfl)

theorem right_missing {d : Nat} (w : Word d) : right ∈ missing w := (missing_exact ..).mpr (.inr (.inl rfl))

theorem point_missing {d : Nat} (w : Word d) (i : Fin (d+1)) : point i (w i) ∈ missing w :=
  (missing_exact ..).mpr (.inr (.inr ⟨i,rfl⟩))

theorem point_not_missing {d : Nat} (w : Word d) (i : Fin (d+1)) (b : Bool) (diff : b ≠ w i) :
    point i b ∉ missing w := by
  intro h
  rcases (missing_exact ..).mp h with l | r | ⟨j,same⟩
  · exact point_ne_left i b l
  · exact point_ne_right i b r
  · obtain ⟨sameIndex,sameBit⟩ := point_injective same
    obtain rfl := Fin.ext sameIndex
    exact diff sameBit

theorem baseline_infeasible {d : Nat} (w : Word d) : ¬ Feasible d (baseline w) := by
  intro model
  have cut := ((feasible_exact ..).mp model).2
  have leftOff := (baseline_false ..).mpr (left_missing w)
  have rightOff := (baseline_false ..).mpr (right_missing w)
  rcases cut with l | r | ⟨i,bound,both⟩
  · exact Bool.false_ne_true (leftOff.symm.trans l)
  · exact Bool.false_ne_true (rightOff.symm.trans r)
  · let j : Fin (d+1) := ⟨i,by omega⟩
    have off := (baseline_false ..).mpr (point_missing w j)
    have on : baseline w (point j (w j)) = true := by
      change baseline w (point i (w j)) = true
      cases h : w j
      · exact both.1
      · exact both.2
    exact Bool.false_ne_true (off.symm.trans on)

theorem added_feasible {d : Nat} (w : Word d) {v : Nat} (used : v ∈ missing w) :
    Feasible d (addOne w v) := by
  apply (feasible_exact ..).mpr
  have lOff := (baseline_false ..).mpr (left_missing w)
  have rOff := (baseline_false ..).mpr (right_missing w)
  rcases (missing_exact ..).mp used with rfl | rfl | ⟨i,rfl⟩
  · exact ⟨.inr (by simp [addOne,left_ne_right.symm,rOff]),.inl (by simp [addOne])⟩
  · exact ⟨.inl (by simp [addOne,left_ne_right,lOff]),.inr (.inl (by simp [addOne]))⟩
  · refine ⟨.inl (by simp [addOne,(point_ne_left i (w i)).symm,lOff]),.inr (.inr ⟨i,by omega,?_⟩)⟩
    have value (b : Bool) : addOne w (point i (w i)) (point i b) = true := by
      by_cases same : b = w i
      · simp [addOne,same]
      · have separate : point i b ≠ point i (w i) := fun h => same ((point_injective h).2)
        have on := (baseline_true ..).mpr (point_not_missing w i b same)
        simp [addOne,separate,on]
    exact ⟨value false,value true⟩

theorem failing_clause_needs {d : Nat} (w : Word d) {r : Clause Nat}
    (failed : r.eval (baseline w) = false) (after : ∀ v ∈ missing w,(r.eval (addOne w v) = true)) :
    ∀ v ∈ missing w, (v,true) ∈ r := by
  intro v used
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (after v used)
  have new : addOne w v l.1 = l.2 := yes
  have old : baseline w l.1 ≠ l.2 := by
    intro law
    have good : r.eval (baseline w) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,law⟩
    exact Bool.false_ne_true (failed.symm.trans good)
  have same : l.1 = v := by
    by_contra apart
    exact old (by simpa [addOne,apart] using new)
  have sign : l.2 = true := by simpa [addOne,same] using new.symm
  have equality : l = (v,true) := Prod.ext same sign
  simpa only [equality] using hl

theorem clause_width_of_missing {d : Nat} (w : Word d) (r : Clause Nat)
    (hits : ∀ v ∈ missing w, (v,true) ∈ r) : d+3 ≤ r.length := by
  let chosen := (missing w).image fun v => (v,true)
  have inj : Function.Injective (fun v : Nat => (v,true)) := fun _ _ eq => (Prod.mk.inj eq).1
  have below : chosen ⊆ r.toFinset := by
    intro lit used
    obtain ⟨v,inside,rfl⟩ := Finset.mem_image.mp used
    exact List.mem_toFinset.mpr (hits v inside)
  calc
    d+3 = (missing w).card := (missing_card w).symm
    _ = chosen.card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ r.toFinset.card := Finset.card_le_card below
    _ ≤ r.length := List.toFinset_card_le r

theorem narrow_consequences_survive {d : Nat} (w : Word d) (f : CNF Nat)
    (sound : ∀ z,Feasible d z → f.eval z = true) (small : ∀ r ∈ f,r.length < d+3) :
    f.eval (baseline w) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  cases value : r.eval (baseline w) with
  | true => rfl
  | false =>
    have needs := failing_clause_needs w value (fun v used =>
      (CNF.eval_eq_true_iff ..).mp (sound _ (added_feasible w used)) r hr)
    exact ((Nat.not_lt_of_ge (clause_width_of_missing w r needs)) (small r hr)).elim

theorem pair_feedback_survives {d : Nat} (w : Word d) (rounds : Nat) :
    (Feedback.Pair.premise (pattern d) (Feedback.Pair.run (pattern d) rounds)).eval (baseline w) = true := by
  apply narrow_consequences_survive w
  · rintro z ⟨base,tint,fit⟩
    exact Feedback.Pair.run_sound base fit rounds
  · intro r used
    have width := Feedback.Pair.premise_width (pattern d) (Feedback.Pair.run (pattern d) rounds) r used
    omega

theorem many_wide_clauses (d : Nat) (f : CNF Nat)
    (exactOnNames : ∀ z : Nat → Bool, f.eval z = true ↔ Feasible d z) :
    2^(d+1) ≤ (f.toFinset.filter fun r => d+3 ≤ r.length).card := by
  classical
  have fail (w : Word d) : ∃ r ∈ f,r.eval (baseline w) = false := by
    by_contra no
    push Not at no
    have good : f.eval (baseline w) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      cases val : c.eval (baseline w) with
      | false => exact (no c used val).elim
      | true => rfl
    exact baseline_infeasible w ((exactOnNames _).mp good)
  choose row listed denied using fail
  have needed (w : Word d) : ∀ v ∈ missing w,(v,true) ∈ row w := by
    apply failing_clause_needs w (denied w)
    exact fun v hv => (CNF.eval_eq_true_iff ..).mp
      ((exactOnNames _).mpr (added_feasible w hv)) _ (listed w)
  let wide := f.toFinset.filter fun r => d+3 ≤ r.length
  let toWide (w : Word d) : ↥wide :=
    ⟨row w,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (listed w),clause_width_of_missing w _ (needed w)⟩⟩
  have inj : Function.Injective toWide := by
    intro a b same
    have sameRow : row a = row b := congrArg Subtype.val same
    funext i
    by_contra diff
    have inRow := needed a (point i (a i)) (point_missing a i)
    rw [sameRow] at inRow
    have on := (baseline_true ..).mpr (point_not_missing b i (a i) diff)
    have trueRow : (row b).eval (baseline b) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨(point i (a i),true),inRow,on⟩
    exact Bool.false_ne_true ((denied b).symm.trans trueRow)
  have bound := Fintype.card_le_of_injective toWide inj
  simpa [Word,wide,Fintype.card_fun] using bound

abbrev Flags := Bool × (Bool × List (Bool × Bool))

def readFlags (d : Nat) (z : Nat → Bool) : Flags :=
  (z left,z right,(List.range (d+1)).map fun i => (z (point i false),z (point i true)))

def check (f : Flags) : Bool :=
  !(f.1 && f.2.1) && (f.1 || f.2.1 || f.2.2.any fun p => p.1 && p.2)

theorem check_exact (d : Nat) (z : Nat → Bool) :
    check (readFlags d z) = true ↔ Feasible d z := by
  rw [feasible_exact]
  simp only [check,readFlags,Bool.and_eq_true_iff,Bool.not_eq_true',Bool.or_eq_true_iff,List.any_eq_true,
    List.mem_map,List.mem_range,Cut]
  have first : ((z left && z right) = false) ↔ z left = false ∨ z right = false := by
    cases z left <;> cases z right <;> decide
  rw [first]
  apply and_congr_right
  intro _
  constructor
  · rintro ((l | r) | ⟨q,⟨i,hi,rfl⟩,full⟩)
    · exact .inl l
    · exact .inr (.inl r)
    · exact .inr (.inr ⟨i,by omega,full⟩)
  · rintro (l | r | ⟨i,hi,full⟩)
    · exact .inl (.inl l)
    · exact .inl (.inr r)
    · exact .inr ⟨_,⟨i,by omega,rfl⟩,full⟩

abbrev encFlags := encPair encBool (encPair encBool (encList (encPair encBool encBool)))

theorem check_poly : ComputableInPolyTime check encFlags encBool := by
  let A := encPair encBool encBool
  let L := encList A
  let left := fst encBool (encPair encBool L)
  let tail := snd encBool (encPair encBool L)
  let a := (snd encFlags A).fst'
  let b := (snd encFlags A).snd'
  let middle := anyWithInput (test := fun (_ : Flags) p => p.1 && p.2) tail.snd' (bool_and' a b)
  exact bool_and' (bool_not.comp (bool_and' left tail.fst')) (bool_or' (bool_or' left tail.fst') middle)

theorem two_layers_control :
    check (readFlags 1 (fun v => v == point 0 false || v == point 1 true)) = false ∧
    check (readFlags 1 (fun v => v == point 0 false || v == point 0 true)) = true := by decide +kernel

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Realize.Layered
