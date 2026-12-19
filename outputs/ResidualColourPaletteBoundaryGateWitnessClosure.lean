import ResidualColourPaletteBoundaryGateWitnessBinarySeparator
import ResidualPhaseRelativeBorderLearn

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open CanonicalResidual.ProjectionWidth.RelativeBorder.Learn (sublist_bits_strict map_bits_strict)
open CanonicalResidual.PhaseSubclause (removeLiteral remove_subset)
open Support (Bank Scope Setup)
open WitnessSplit (Covered)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

abbrev Oracle := GuardImplicationTable.Oracle
abbrev Trial := Oracle × Clause Nat

def short (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def binary (f : CNF Nat) : CNF Nat := f.filter short

def request (r : Clause Nat) (l : Literal Nat) : Clause Nat :=
  l :: (removeLiteral r l).map CanonicalResidual.ProjectionWidth.Unate.flip

def droppable (q : Trial) (l : Literal Nat) : Bool :=
  UnitConsequences.rejects (q.1,request q.2 l)

def trim (q : Trial) : Clause Nat :=
  if short q.2 then q.2
  else (q.2.find? (droppable q)).elim q.2 (removeLiteral q.2)

def step (f : CNF Nat) : CNF Nat :=
  let o := GuardImplicationTable.build (binary f)
  f.map fun r => trim (o,r)

def bits (f : CNF Nat) : Nat := (encCNF f).length

def close (f : CNF Nat) : CNF Nat := step^[bits f] f

def Ready (f : CNF Nat) : Prop :=
  ∀ r ∈ f,short r = false → ∀ l ∈ r,
    droppable (GuardImplicationTable.build (binary f),r) l = false

def verdict (f : CNF Nat) : Option Bool :=
  if (GuardImplicationTable.build (binary f)).1 then some false
  else if WitnessBinary.fits f then some true else none

def decideFormula (f : CNF Nat) : Option Bool := verdict (close f)

def decideLocal (s : Scope) : Option Bool :=
  if WitnessBinary.fits s.2 then WitnessBinary.decideLocal s
  else (decideFormula (WitnessBinary.formula s)).orElse fun _ => WitnessBinary.decideLocal s

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => decideLocal (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessBinary.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem binary_width (f : CNF Nat) : ∀ r ∈ binary f,r.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

private theorem flip_off (a : Nat → Bool) (p : Literal Nat) :
    a (CanonicalResidual.ProjectionWidth.Unate.flip p).1 =
      (CanonicalResidual.ProjectionWidth.Unate.flip p).2 ↔ a p.1 ≠ p.2 := by
  rcases p with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [CanonicalResidual.ProjectionWidth.Unate.flip,h]

theorem droppable_exact (f : CNF Nat) (r : Clause Nat) (l : Literal Nat) :
    droppable (GuardImplicationTable.build (binary f),r) l = true ↔
      ∀ a, (binary f).eval a = true → a l.1 = l.2 → (removeLiteral r l).eval a = true := by
  rw [droppable, UnitConsequences.rejects_exact (binary_width f)]
  constructor
  · intro rejects a model on
    apply Bool.eq_true_of_not_eq_false
    intro none
    apply rejects
    refine ⟨a,model,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact on
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
      apply (flip_off a k).mpr
      intro yes
      have impossible := (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,yes⟩
      rw [none] at impossible
      cases impossible
  · intro forces ⟨a,model,pins⟩
    obtain ⟨k,hk,on⟩ := (Clause.eval_eq_true_iff ..).mp (forces a model (pins l List.mem_cons_self))
    exact ((flip_off a k).mp (pins _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hk)))) on

private theorem remove_eval {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} {a : Nat → Bool}
    (found : droppable (GuardImplicationTable.build (binary f),r) l = true)
    (base : (binary f).eval a = true) (row : r.eval a = true) :
    (removeLiteral r l).eval a = true := by
  obtain ⟨p,hp,on⟩ := (Clause.eval_eq_true_iff ..).mp row
  by_cases e : p = l
  · subst p
    exact (droppable_exact f r l).mp found a base on
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [e]⟩,on⟩

theorem trim_sublist (q : Trial) : (trim q).Sublist q.2 := by
  unfold trim
  split
  · exact List.Sublist.refl _
  · cases h : q.2.find? (droppable q) with
    | none => exact List.Sublist.refl _
    | some p => exact List.filter_sublist (l := q.2) (p := (· != p))

private theorem trim_short (q : Trial) (tiny : short q.2 = true) : trim q = q.2 := by
  simp only [trim,tiny,ite_true]

theorem step_eval (f : CNF Nat) (a : Nat → Bool) : (step f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro model r hr
    have pass := model _ (List.mem_map_of_mem hr)
    obtain ⟨p,hp,on⟩ := (Clause.eval_eq_true_iff ..).mp pass
    exact (Clause.eval_eq_true_iff ..).mpr ⟨p,(trim_sublist _).subset hp,on⟩
  · intro model r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    let o := GuardImplicationTable.build (binary f)
    have pass := model c hc
    have base : (binary f).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => model r (List.mem_filter.mp hr).1)
    by_cases tiny : short c = true
    · exact (trim_short (o,c) tiny).symm ▸ pass
    · unfold trim
      rw [ite_eq_right tiny]
      cases h : c.find? (droppable (o,c)) with
      | none => simpa only [h,Option.elim_none] using pass
      | some p =>
        simpa only [h,Option.elim_some] using
          (remove_eval (f := f) (r := c) (l := p) (List.find?_some h) base pass)

private abbrev L := encPair encNat encBool
private abbrev R := encList L

theorem step_bits (f : CNF Nat) : bits (step f) ≤ bits f :=
  length_encList_map_le R R (fun r _ => length_encList_sublist L (trim_sublist (_,r)))

private theorem trim_strict {q : Trial} {p : Literal Nat}
    (wide : short q.2 = false) (found : q.2.find? (droppable q) = some p) :
    (R (trim q)).length < (R q.2).length := by
  apply sublist_bits_strict L (trim_sublist q)
  intro same
  have used := List.mem_of_find?_eq_some found
  have gone : p ∉ trim q := by
    simp [trim,wide,found,removeLiteral]
  exact gone (same.symm ▸ used)

private theorem ready_of_equal_bits {f : CNF Nat} (equal : bits (step f) = bits f) : Ready f := by
  intro r hr wide p hp
  apply Bool.eq_false_of_not_eq_true
  intro hit
  let o := GuardImplicationTable.build (binary f)
  cases h : r.find? (droppable (o,r)) with
  | none => exact (List.find?_eq_none.mp h p hp hit).elim
  | some q =>
    have strict : bits (step f) < bits f :=
      map_bits_strict R (fun c _ => length_encList_sublist L (trim_sublist (o,c)))
        ⟨r,hr,trim_strict (q := (o,r)) wide h⟩
    omega

theorem step_fixed_iff (f : CNF Nat) : step f = f ↔ Ready f := by
  constructor
  · intro h
    exact ready_of_equal_bits (congrArg bits h)
  · intro ready
    change f.map _ = f
    refine Eq.trans ?_ (List.map_id f)
    apply List.map_congr_left
    intro r hr
    by_cases tiny : short r = true
    · exact trim_short _ tiny
    · have none : r.find? (droppable (GuardImplicationTable.build (binary f),r)) = none :=
        List.find?_eq_none.mpr (fun p hp => by rw [ready r hr (Bool.eq_false_of_not_eq_true tiny) p hp]; decide)
      simp [trim,tiny,none]

theorem step_descends {f : CNF Nat} (moves : step f ≠ f) : bits (step f) < bits f :=
  lt_of_le_of_ne (step_bits f) (fun h => moves ((step_fixed_iff f).mpr (ready_of_equal_bits h)))

theorem close_fixed (f : CNF Nat) : Ready (close f) := by
  have settles (n : Nat) (g : CNF Nat) (enough : bits g ≤ n) : step (step^[n] g) = step^[n] g := by
    induction n generalizing g with
    | zero =>
      by_contra moves
      have drops := step_descends (f := g) moves
      omega
    | succ n ih =>
      by_cases same : step g = g
      · simpa only [Function.iterate_fixed same] using same
      · have drops := step_descends same
        rw [Function.iterate_succ_apply]
        exact ih (step g) (by omega)
  exact (step_fixed_iff _).mp (settles _ _ le_rfl)

theorem close_of_iterate {f : CNF Nat} {n : Nat} (within : n ≤ bits f)
    (fixed : step (step^[n] f) = step^[n] f) : close f = step^[n] f := by
  unfold close
  have index : bits f = bits f - n + n := by omega
  conv_lhs => rw [index,Function.iterate_add_apply]
  exact Function.iterate_fixed fixed (bits f - n)

theorem close_eval (f : CNF Nat) (a : Nat → Bool) : (close f).eval a = f.eval a := by
  have carry (n : Nat) : (step^[n] f).eval a = f.eval a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_eval,ih]
  exact carry _

theorem fixed_option_realizable {f : CNF Nat} (ready : Ready f) {r : Clause Nat}
    (hr : r ∈ f) (wide : short r = false) {l : Literal Nat} (hl : l ∈ r) :
    ∃ a, (binary f).eval a = true ∧ a l.1 = l.2 ∧ (removeLiteral r l).eval a = false := by
  classical
  have openChoice := ready r hr wide l hl
  have possible : UnitConsequences.Feasible (binary f) (request r l) := by
    by_contra no
    have excluded := (UnitConsequences.rejects_exact (binary_width f) (request r l)).mpr no
    exact Bool.noConfusion (excluded.symm.trans openChoice)
  obtain ⟨a,model,pins⟩ := possible
  refine ⟨a,model,pins l List.mem_cons_self,Bool.eq_false_iff.mpr ?_⟩
  intro present
  obtain ⟨p,hp,on⟩ := (Clause.eval_eq_true_iff ..).mp present
  exact ((flip_off a p).mp (pins _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))) on

theorem no_short_choice_fixed {s : Scope} (wide : ∀ r ∈ s.2,2 < r.length)
    (admitted : ∀ p ∈ s.2.flatten,Support.allowedPair s.1 p p = true) :
    step (WitnessBinary.formula s) = WitnessBinary.formula s := by
  have negative (r : Clause Nat) (hr : r ∈ WitnessBinary.constraints (s.1,WitnessBinary.alphabet s.2)) :
      short r = true := by
    obtain ⟨p,_,part⟩ := List.mem_flatMap.mp hr
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp part
    rfl
  have onlyExclusions : binary (WitnessBinary.formula s) =
      WitnessBinary.constraints (s.1,WitnessBinary.alphabet s.2) := by
    unfold binary WitnessBinary.formula
    rw [List.filter_append,List.filter_eq_self.mpr negative]
    have none : (s.2.map (List.map WitnessBinary.offer)).filter short = [] :=
      List.filter_eq_nil_iff.mpr (by
        intro c hc
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
        intro allowed
        have small : (r.map WitnessBinary.offer).length ≤ 2 := of_decide_eq_true allowed
        exact Nat.not_le_of_lt (wide r hr) (by simpa only [List.length_map] using small))
    rw [none,List.nil_append]
  apply (step_fixed_iff _).mpr
  intro r hr large l hl
  rcases List.mem_append.mp hr with positive | excluded
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp positive
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    let a (v : Nat) := v == WitnessBinary.name u
    have off (p : Literal Nat) (diff : p ≠ u) : a (WitnessBinary.name p) = false :=
      Bool.eq_false_iff.mpr (fun h => diff (WitnessBinary.name_injective (beq_iff_eq.mp h)))
    have model : (binary (WitnessBinary.formula s)).eval a = true := by
      rw [onlyExclusions,CNF.eval_eq_true_iff]
      intro r hr
      obtain ⟨p,_,part⟩ := List.mem_flatMap.mp hr
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp part
      apply (Clause.eval_eq_true_iff ..).mpr
      by_cases eq : p = u
      · subst p
        have diff : q ≠ u := by
          intro e
          subst q
          have ok := admitted u (List.mem_flatten.mpr ⟨c,hc,hu⟩)
          have rejects := (List.mem_filter.mp hq).2
          simp [ok] at rejects
        exact ⟨(WitnessBinary.name q,false),List.mem_cons_of_mem _ List.mem_cons_self,off q diff⟩
      · exact ⟨(WitnessBinary.name p,false),List.mem_cons_self,off p eq⟩
    apply Bool.eq_false_of_not_eq_true
    intro drop
    have holds : a (WitnessBinary.offer u).1 = (WitnessBinary.offer u).2 := beq_self_eq_true _
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp ((droppable_exact _ _ _).mp drop a model holds)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    have diff : v ≠ u := fun e => (bne_iff_ne.mp (List.mem_filter.mp used).2) (congrArg WitnessBinary.offer e)
    exact Bool.noConfusion ((off v diff).symm.trans on)
  · exact Bool.noConfusion ((negative _ excluded).symm.trans large)

theorem verdict_exact {f : CNF Nat} {b : Bool} (hit : verdict f = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold verdict at hit
  split at hit
  · rename_i bad
    cases hit
    have no := (GuardImplicationTable.conflict_exact (binary_width f)).mp bad
    refine ⟨Bool.noConfusion,?_⟩
    rintro ⟨a,model⟩
    exact (no ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1)⟩).elim
  · rename_i clean
    split at hit
    · rename_i fit
      cases hit
      have same : binary f = f := List.filter_eq_self.mpr (List.all_eq_true.mp fit)
      have sat : (binary f).Satisfiable :=
        not_not.mp (fun no => clean ((GuardImplicationTable.conflict_exact (binary_width f)).mpr no))
      exact ⟨fun _ => same ▸ sat,fun _ => rfl⟩
    · cases hit

theorem decide_formula_exact {f : CNF Nat} {b : Bool} (hit : decideFormula f = some b) :
    b = true ↔ f.Satisfiable := by
  exact (verdict_exact hit).trans (by simp only [CNF.Satisfiable,close_eval])

theorem decide_local_exact {s : Scope} {b : Bool} (hit : decideLocal s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  unfold decideLocal at hit
  split at hit
  · exact WitnessBinary.decide_local_exact hit
  · cases h : decideFormula (WitnessBinary.formula s) with
    | none => exact WitnessBinary.decide_local_exact (by simpa [h] using hit)
    | some v =>
      have same : v = b := by simpa [h] using hit
      exact same ▸ (decide_formula_exact h).trans (WitnessBinary.formula_exact s)

theorem direct_exact {s : Scope} {b : Bool} (hit : direct s = some b) :
    b = true ↔ ∀ g ∈ WitnessSplit.components s,Covered s.1 g := by
  change WitnessSeparator.meetAnswers _ = some b at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((decide_local_exact bad).mpr (each g hg))
  · exact ⟨fun _ g hg => (decide_local_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((WitnessSeparator.board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i live
    have sat : (Cones.board f).Satisfiable :=
      not_not.mp (fun no => live ((WitnessSeparator.board_flag f).mpr no))
    exact (direct_exact hit).trans ⟨fun each => (WitnessSplit.decomposition_exact f).mpr ⟨sat,each⟩,
      fun yes => ((WitnessSplit.decomposition_exact f).mp yes).2⟩

theorem run_bank_exact {b : Bank} {r : Bool} (hit : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessBinary.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessClosure
