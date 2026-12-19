import ResidualGuardedLayerBankBranchPortVetoStar

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle)

set_option maxHeartbeats 1300000

abbrev Setup := CNF Nat × (List SignedStar × CNF Nat)

def setup (f : CNF Nat) : Setup :=
  ((LocalBinary.start f).1,(guards f).map (fun l => (l,star f l)),StarConsequences.catalog f)

def reports (s : Setup) (learned : CNF Nat) : List Report :=
  s.2.1.map (report (s.1 ++ learned))

def keep (tables : List Report) (learned : CNF Nat) (r : Clause Nat) : Bool :=
  learned.contains r || tables.any (fun p => read p r)

def grow (s : Setup) (learned : CNF Nat) : CNF Nat :=
  let tables := reports s learned
  s.2.2.filter (keep tables learned)

def rounds (s : Setup) (fuel : Nat) : CNF Nat := (grow s)^[fuel] []

def closure (f : CNF Nat) : CNF Nat := rounds (setup f) (StarConsequences.catalog f).length

theorem grow_sublist (s : Setup) (l : CNF Nat) : (grow s l).Sublist s.2.2 := List.filter_sublist

theorem rounds_sublist (s : Setup) (n : Nat) : (rounds s n).Sublist s.2.2 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact grow_sublist _ _

theorem grow_mem {f k : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (within : k ⊆ StarConsequences.catalog f) (r : Clause Nat) :
    r ∈ grow (setup f) k ↔ r ∈ StarConsequences.catalog f ∧
      (r ∈ k ∨ ∃ l ∈ guards f, Anchored l r ∧ ∀ a,
        ((LocalBinary.start f).1 ++ k : CNF Nat).eval a = true →
        (star f l).eval a = true → r.eval a = true) := by
  have narrow : LocalBinary.Binary ((LocalBinary.start f).1 ++ k) := by
    intro c used
    exact (List.mem_append.mp used).elim (LocalBinary.start_binary f c)
      (fun hk => ((StarConsequences.catalog_mem f c).mp (within hk)).1)
  simp only [grow,keep,setup,reports,List.map_map,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,
    List.any_eq_true,List.mem_map]
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p,⟨l,present,rfl⟩,yes⟩
    exact ⟨l,present,(read_exact _ _ (phase_binary narrow small l) r).mp yes⟩
  · rintro ⟨l,present,spec⟩
    exact ⟨_,⟨l,present,rfl⟩,(read_exact _ _ (phase_binary narrow small l) r).mpr spec⟩

private theorem model_subset {f g : CNF Nat} (part : g ⊆ f) {a : Nat → Bool}
    (model : f.eval a = true) : g.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (part used))

theorem grow_monotone {f k l : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (withinK : k ⊆ StarConsequences.catalog f) (withinL : l ⊆ StarConsequences.catalog f) (part : k ⊆ l) :
    grow (setup f) k ⊆ grow (setup f) l := by
  intro r used
  apply (grow_mem small withinL r).mpr
  obtain ⟨inCatalog,old | ⟨p,present,anchor,entails⟩⟩ := (grow_mem small withinK r).mp used
  · exact ⟨inCatalog,Or.inl (part old)⟩
  · refine ⟨inCatalog,Or.inr ⟨p,present,anchor,?_⟩⟩
    intro a core localModel
    have sub : ((LocalBinary.start f).1 ++ k : CNF Nat) ⊆ (LocalBinary.start f).1 ++ l :=
      fun c hc => (List.mem_append.mp hc).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (part h))
    exact entails a (model_subset sub core) localModel

theorem rounds_model {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3) (a : Nat → Bool)
    (model : f.eval a = true) (k : Nat) : (rounds (setup f) k).eval a = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have within := (rounds_sublist (setup f) k).subset
    simp only [rounds,Function.iterate_succ_apply']
    change (grow (setup f) (rounds (setup f) k)).eval a = true
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨_,old | ⟨p,_,_,entails⟩⟩ := (grow_mem small within r).mp used
    · exact (CNF.eval_eq_true_iff ..).mp ih r old
    · have baseGood : (LocalBinary.start f).1.eval a = true :=
        model_subset (fun _ h => (List.mem_filter.mp h).1) model
      exact entails a (by rw [CNF.eval_append,baseGood,ih]; rfl) (model_subset (star_subset f p) model)

private theorem grow_preserves_sublist {s : Setup} {l : CNF Nat}
    (canonical : ∃ test : Clause Nat → Bool, l = s.2.2.filter test) : l.Sublist (grow s l) := by
  obtain ⟨test,eq⟩ := canonical
  have refilter : (grow s l).filter test = l := by
    unfold grow
    conv_rhs => rw [eq]
    rw [List.filter_filter]
    apply List.filter_congr
    intro r used
    cases flag : test r
    · simp
    · have present : l.contains r = true := List.contains_iff_mem.mpr (eq.symm ▸ List.mem_filter.mpr ⟨used,flag⟩)
      simp only [keep,present,Bool.true_or,Bool.true_and]
  have sub : ((grow s l).filter test).Sublist (grow s l) := List.filter_sublist
  rw [refilter] at sub
  exact sub

private theorem fixed_after (s : Setup) (fuel : Nat) (l : CNF Nat)
    (canonical : ∃ test : Clause Nat → Bool, l = s.2.2.filter test)
    (budget : s.2.2.length ≤ fuel + l.length) : grow s ((grow s)^[fuel] l) = (grow s)^[fuel] l := by
  induction fuel generalizing l with
  | zero =>
    have up := grow_preserves_sublist canonical
    have cap := (grow_sublist s l).length_le
    have lower := up.length_le
    exact (up.eq_of_length (by omega)).symm
  | succ fuel ih =>
    have up := grow_preserves_sublist canonical
    by_cases eq : grow s l = l
    · rw [Function.iterate_fixed eq,eq]
    · have step : l.length < (grow s l).length := by
        apply lt_of_le_of_ne up.length_le
        exact fun len => eq (up.eq_of_length len).symm
      rw [Function.iterate_succ_apply]
      exact ih (grow s l) ⟨keep (reports s l) l,rfl⟩ (by omega)

theorem closure_fixed (f : CNF Nat) : grow (setup f) (closure f) = closure f :=
  fixed_after (setup f) (StarConsequences.catalog f).length [] ⟨fun _ => false,by simp⟩ (by simp [setup])

theorem closure_least {f l : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (within : l ⊆ StarConsequences.catalog f) (fixed : grow (setup f) l = l) : closure f ⊆ l := by
  have allRounds (n : Nat) : rounds (setup f) n ⊆ l := by
    induction n with
    | zero => exact fun _ used => (List.not_mem_nil used).elim
    | succ n ih =>
      simp only [rounds,Function.iterate_succ_apply']
      change grow (setup f) (rounds (setup f) n) ⊆ l
      simpa only [fixed] using grow_monotone small (rounds_sublist (setup f) n).subset within ih
  exact allRounds _

def addLearned (f : CNF Nat) : CNF Nat :=
  if StarConsequences.widthCheck f then f ++ closure f else f

theorem addLearned_exact (f : CNF Nat) (a : Nat → Bool) :
    (addLearned f).eval a = true ↔ f.eval a = true := by
  unfold addLearned
  split
  · rename_i w
    have width : ∀ r ∈ f, r.length ≤ 3 := by simpa [StarConsequences.widthCheck,List.all_eq_true] using w
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨And.left,fun model => ⟨model,rounds_model width a model _⟩⟩
  · rfl

def solve (f : CNF Nat) : Option Bool :=
  if StarConsequences.widthCheck f then StarConsequences.finish f (closure f) else none

theorem solve_exact {f : CNF Nat} {answer : Bool} (got : solve f = some answer) :
    answer = true ↔ f.Satisfiable := by
  unfold solve at got
  split at got
  · rename_i w
    have width : ∀ r ∈ f, r.length ≤ 3 := by simpa [StarConsequences.widthCheck,List.all_eq_true] using w
    apply StarConsequences.finish_exact _ (fun a model => rounds_model width a model _) got
    intro r used
    exact ((StarConsequences.catalog_mem f r).mp ((rounds_sublist (setup f) _).subset used)).1
  · cases got

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star
