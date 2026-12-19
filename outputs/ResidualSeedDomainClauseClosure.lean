import ResidualSeedDomainClauseMinimum
import ResidualSeedDomainImplicationCoverEntry

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open BranchAgreement (Lit)
open ImplicationCover (Oracle base base_width falsifiable falsifiable_exact)

def narrow (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def reduceRow (o : Oracle) (r : Clause Nat) : Option (Clause Nat) :=
  if r.length ≤ 2 then some r else
    if falsifiable o r then some (minimum o r) else none

def scan (o : Oracle) (f : CNF Nat) : CNF Nat := f.filterMap (reduceRow o)

def stage (f : CNF Nat) : CNF Nat :=
  if narrow f then f else scan (GuardImplicationTable.build (base f)) f

def literals (f : CNF Nat) : Nat := f.flatten.length

def tick (s : Bool × CNF Nat) : Bool × CNF Nat :=
  if s.1 then s else
    let next := stage s.2
    (next == s.2,next)

def normalize (f : CNF Nat) : CNF Nat := ((tick)^[literals f] (false,f)).2

theorem narrow_exact (f : CNF Nat) : narrow f = true ↔ ∀ r ∈ f, r.length ≤ 2 := by
  simp [narrow,List.all_eq_true]

theorem reached_sublist {o : Oracle} {r s : Clause Nat} (hit : reduceRow o r = some s) : s.Sublist r := by
  unfold reduceRow at hit
  split at hit
  · cases hit
    exact List.Sublist.refl _
  · split at hit
    · cases hit
      exact minimum_sublist _ _
    · cases hit

private theorem empty_wide {o : Oracle} {r : Clause Nat} (hit : reduceRow o r = none) :
    2 < r.length := by
  unfold reduceRow at hit
  split at hit
  · contradiction
  · omega

private theorem short_retained (o : Oracle) {r : Clause Nat} (h : r.length ≤ 2) :
    reduceRow o r = some r := by simp [reduceRow,h]

theorem scan_model (f : CNF Nat) (a : Nat → Bool) :
    (scan (GuardImplicationTable.build (base f)) f).eval a = f.eval a := by
  let low := base f
  let o := GuardImplicationTable.build low
  change (scan o f).eval a = _
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro cleaned
    have baseModel : low.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => by
      obtain ⟨source,small⟩ := List.mem_filter.mp hr
      exact (CNF.eval_eq_true_iff ..).mp cleaned r
        (List.mem_filterMap.mpr ⟨r,source,short_retained o (of_decide_eq_true small)⟩)
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    by_cases short : r.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp baseModel r (List.mem_filter.mpr ⟨hr,decide_eq_true short⟩)
    cases check : falsifiable o r with
    | false =>
      by_contra h
      have result := (falsifiable_exact (base_width f) r).mpr ⟨a,baseModel,Bool.eq_false_of_not_eq_true h⟩
      change falsifiable o r = true at result
      rw [check] at result
      cases result
    | true =>
      have selected : minimum o r ∈ scan o f := List.mem_filterMap.mpr
        ⟨r,hr,by simp [reduceRow,short,check]⟩
      exact (minimum_equivalent (base_width f) r a baseModel).trans
        ((CNF.eval_eq_true_iff ..).mp cleaned _ selected)
  · intro model
    have baseModel : low.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
    apply (CNF.eval_eq_true_iff ..).mpr
    intro s hs
    obtain ⟨r,hr,choice⟩ := List.mem_filterMap.mp hs
    have pays := (CNF.eval_eq_true_iff ..).mp model r hr
    by_cases short : r.length ≤ 2
    · have equal : r = s := Option.some.inj ((short_retained o short).symm.trans choice)
      exact equal ▸ pays
    · cases check : falsifiable o r with
      | false => simp [reduceRow,short,check] at choice
      | true =>
        have equal : minimum o r = s := by
          rw [reduceRow,ite_eq_right short,ite_eq_left check] at choice
          exact Option.some.inj choice
        exact equal ▸ ((minimum_equivalent (base_width f) r a baseModel).symm.trans pays)

theorem stage_model (f : CNF Nat) (a : Nat → Bool) : (stage f).eval a = f.eval a := by
  unfold stage
  split
  · rfl
  · exact scan_model f a

theorem base_grows (f : CNF Nat) : base f ⊆ base (stage f) := by
  intro r hr
  obtain ⟨used,short⟩ := List.mem_filter.mp hr
  apply List.mem_filter.mpr
  refine ⟨?_,short⟩
  unfold stage
  split
  · exact used
  · exact List.mem_filterMap.mpr ⟨r,used,short_retained _ (of_decide_eq_true short)⟩

private theorem scan_cons_nil {o : Oracle} {r : Clause Nat} {rs : CNF Nat}
    (h : reduceRow o r = none) : scan o (r::rs) = scan o rs := by simp [scan,h]

private theorem scan_cons_some {o : Oracle} {r s : Clause Nat} {rs : CNF Nat}
    (h : reduceRow o r = some s) : scan o (r::rs) = s :: scan o rs := by simp [scan,h]

private theorem literals_cons (r : Clause Nat) (rs : CNF Nat) :
    literals (r::rs) = r.length + literals rs := by simp [literals]

theorem scan_budget (o : Oracle) (f : CNF Nat) :
    literals (scan o f) ≤ literals f ∧
      (literals (scan o f) = literals f →
        scan o f = f ∧ ∀ r ∈ f, reduceRow o r = some r) := by
  induction f with
  | nil => simp [scan]
  | cons r rs ih =>
    cases h : reduceRow o r with
    | none =>
      rw [scan_cons_nil h,literals_cons]
      have pos := empty_wide h
      have le := ih.1
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
    | some q =>
      rw [scan_cons_some h,literals_cons,literals_cons]
      have sub := reached_sublist h
      have a := sub.length_le
      have b := ih.1
      refine ⟨by omega,fun eq => ?_⟩
      have sameRow : q = r := sub.eq_of_length (by omega)
      have ⟨sameTail,each⟩ := ih.2 (by omega)
      refine ⟨by rw [sameRow,sameTail],fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | tail
      · exact h.trans (congrArg some sameRow)
      · exact each _ tail

theorem stage_budget (f : CNF Nat) :
    literals (stage f) ≤ literals f ∧ (literals (stage f) = literals f → stage f = f) := by
  unfold stage
  split
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  · have proof := scan_budget (GuardImplicationTable.build (base f)) f
    exact ⟨proof.1,fun h => (proof.2 h).1⟩

theorem normalize_iterate (f : CNF Nat) : normalize f = stage^[literals f] f := by
  have next (s : Bool × CNF Nat) (steady : s.1 = true → stage s.2 = s.2) :
      (tick s).2 = stage s.2 ∧ ((tick s).1 = true → stage (tick s).2 = (tick s).2) := by
    by_cases done : s.1 = true
    · rw [tick,ite_eq_left done]
      exact ⟨(steady done).symm,steady⟩
    · rw [tick,ite_eq_right done]
      exact ⟨rfl,fun h => congrArg stage (beq_iff_eq.mp h)⟩
  have loop (n : Nat) :
      let s := tick^[n] (false,f)
      s.2 = stage^[n] f ∧ (s.1 = true → stage s.2 = s.2) := by
    induction n with
    | zero => exact ⟨rfl,by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(next _ ih.2).1.trans (congrArg stage ih.1),(next _ ih.2).2⟩
  exact (loop _).1

theorem normalize_fixed (f : CNF Nat) : stage (normalize f) = normalize f := by
  have reaches (n : Nat) (g : CNF Nat) (cap : literals g ≤ n) : stage (stage^[n] g) = stage^[n] g := by
    induction n generalizing g with
    | zero =>
      have h := stage_budget g
      exact h.2 (by omega)
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      by_cases same : stage g = g
      · rw [same,Function.iterate_fixed same n,same]
      · have h := stage_budget g
        have drop : literals (stage g) < literals g := h.1.lt_of_ne (fun eq => same (h.2 eq))
        exact ih _ (by omega)
  rw [normalize_iterate]
  exact reaches _ _ (Nat.le_refl _)

theorem normalize_idempotent (f : CNF Nat) : normalize (normalize f) = normalize f := by
  rw [normalize_iterate,Function.iterate_fixed (normalize_fixed f)]

theorem normalize_model (f : CNF Nat) (a : Nat → Bool) : (normalize f).eval a = f.eval a := by
  rw [normalize_iterate]
  suffices h : ∀ n, (stage^[n] f).eval a = f.eval a from h _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (by rw [Function.iterate_succ_apply',stage_model,ih])

theorem fixed_wide_minimal {f : CNF Nat} (fixed : stage f = f) {r s : Clause Nat}
    (used : r ∈ f) (wide : 2 < r.length) (equiv : Equivalent (base f) r s) : r.length ≤ s.length := by
  have openStage : narrow f ≠ true := fun no => Nat.not_le_of_gt wide ((narrow_exact f).mp no _ used)
  rw [stage,ite_eq_right openStage] at fixed
  have stays := ((scan_budget _ f).2 (congrArg literals fixed)).2 r used
  have notShort : ¬ r.length ≤ 2 := Nat.not_le_of_gt wide
  rw [reduceRow,ite_eq_right notShort] at stays
  cases choice : falsifiable (GuardImplicationTable.build (base f)) r with
  | false => simp [choice] at stays
  | true =>
    have equal : minimum (GuardImplicationTable.build (base f)) r = r := by
      rw [choice] at stays
      exact Option.some.inj stays
    rw [← equal]
    exact minimum_length (base_width f) choice equiv

def resolve (f : CNF Nat) : Option Bool :=
  let g := normalize f
  if narrow g then some (TwoSAT.solve g) else none

theorem resolve_exact {f : CNF Nat} {b : Bool} (hit : resolve f = some b) :
    b = true ↔ f.Satisfiable := by
  change (if narrow (normalize f) then some (TwoSAT.solve (normalize f)) else none) = some b at hit
  split at hit
  · rename_i narrowForm
    have width := (narrow_exact _).mp narrowForm
    have same : TwoSAT.solve (normalize f) = b := Option.some.inj hit
    rw [← same,TwoSAT.solve_eq_true_iff,and_iff_right width]
    simp only [CNF.Satisfiable,normalize_model]
  · cases hit

def retry (f : CNF Nat) : Option Bool :=
  (ImplicationCover.attempt (normalize f)).orElse fun _ => ImplicationCover.attempt f

def attempt (f : CNF Nat) : Option Bool :=
  (resolve f).orElse fun _ => retry f

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : resolve f with
  | some c => exact resolve_exact (by simpa [attempt,h] using hit)
  | none =>
    cases other : ImplicationCover.attempt (normalize f) with
    | none => exact ImplicationCover.attempt_sound (by simpa [attempt,retry,h,other] using hit)
    | some c =>
      have result : ImplicationCover.attempt (normalize f) = some b := by
        have same : c = b := by simpa [attempt,retry,h,other] using hit
        exact other.trans (congrArg some same)
      simpa only [CNF.Satisfiable,normalize_model] using ImplicationCover.attempt_sound result

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : ImplicationCover.attempt f = some b) :
    attempt f = some b := by
  cases got : attempt f with
  | none =>
    cases h : resolve f with
    | some _ => simp [attempt,h] at got
    | none =>
      cases other : ImplicationCover.attempt (normalize f) <;> simp [attempt,retry,h,other,hit] at got
  | some c =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((attempt_sound got).trans (ImplicationCover.attempt_sound hit).symm))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum
