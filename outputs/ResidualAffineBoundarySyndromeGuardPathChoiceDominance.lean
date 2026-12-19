import ResidualAffineBoundarySyndromeGuardPathChoiceComponentsRaw
import ResidualProjectedPinsSharedOracleNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (viable_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared (compatible check extend extend_exact pairwise_extend)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4200

abbrev Model (base f : CNF Nat) :=
  ∃ a : Assignment, base.eval a = true ∧ f.eval a = true

def watch (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  (f.filter (· != r)).flatten

def transfers (o : Oracle) (port : Clause Nat) (old fresh : Literal Nat) : Bool :=
  compatible o fresh fresh &&
    port.all fun l => !compatible o old l || compatible o fresh l

def dropOK (o : Oracle) (port r : Clause Nat) (old : Literal Nat) : Bool :=
  r.any fun fresh => (fresh != old) && transfers o port old fresh

def candidate (o : Oracle) (f : CNF Nat) (r : Clause Nat) : Option (Literal Nat) :=
  r.find? (dropOK o (watch f r) r)

def deletion (o : Oracle) (f : CNF Nat) : Option (Clause Nat × Literal Nat) :=
  f.findSome? fun r => (candidate o f r).map (r,·)

def erase (r : Clause Nat) (old : Literal Nat) : Clause Nat :=
  r.filter (· != old)

def replace (r : Clause Nat) (old : Literal Nat) (s : Clause Nat) : Clause Nat :=
  if s == r then erase r old else s

def step (o : Oracle) (f : CNF Nat) : Option (CNF Nat) :=
  (deletion o f).map fun (r,old) => f.map (replace r old)

theorem transfers_iff {o : Oracle} {port : Clause Nat} {old fresh : Literal Nat} :
    transfers o port old fresh = true ↔ compatible o fresh fresh = true ∧
      ∀ l ∈ port, compatible o old l = true → compatible o fresh l = true := by
  simp [transfers,List.all_eq_true,Bool.or_eq_true,or_iff_not_imp_left]

theorem deletion_spec {o : Oracle} {f : CNF Nat} {r : Clause Nat} {old : Literal Nat}
    (found : deletion o f = some (r,old)) :
    r ∈ f ∧ old ∈ r ∧ ∃ fresh ∈ erase r old, transfers o (watch f r) old fresh = true := by
  obtain ⟨s,seen,picked⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨x,pick,eq⟩ := Option.map_eq_some_iff.mp picked
  cases eq
  have test : dropOK o (watch f r) r old = true := List.find?_some pick
  obtain ⟨fresh,used,yes⟩ := List.any_eq_true.mp test
  obtain ⟨different,can⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨seen,List.mem_of_find?_eq_some pick,⟨fresh,List.mem_filter.mpr ⟨used,different⟩,can⟩⟩

private theorem compatible_of_model {base : CNF Nat} (binary : ∀ s ∈ base, s.length ≤ 2)
    {a : Assignment} (model : base.eval a = true) {l k : Literal Nat}
    (hl : a l.1 = l.2) (hk : a k.1 = k.2) : compatible (build base) l k = true := by
  have live := (viable_exact binary [l,k]).mpr ⟨a,model,by
    intro z hz
    rcases List.mem_pair.mp hz with rfl | rfl
    · exact hl
    · exact hk⟩
  rw [← pairwise_extend binary] at live
  simp only [check,Bool.and_eq_true,List.all_eq_true] at live
  exact live.2 l (by simp) k (by simp)

theorem replacement_exact {base f : CNF Nat} {r : Clause Nat} {old fresh : Literal Nat}
    (binary : ∀ s ∈ base, s.length ≤ 2) (kept : fresh ∈ erase r old)
    (transfer : transfers (build base) (watch f r) old fresh = true) :
    Model base (f.map (replace r old)) ↔ Model base f := by
  constructor
  · rintro ⟨a,model,all⟩
    refine ⟨a,model,(CNF.eval_eq_true_iff ..).mpr fun s hs => ?_⟩
    have row := (CNF.eval_eq_true_iff ..).mp all _ (List.mem_map_of_mem hs)
    by_cases same : s = r
    · subst s
      simp only [replace,beq_self_eq_true,ite_true] at row
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp row
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,yes⟩
    · simpa [replace,same] using row
  · rintro ⟨a,model,all⟩
    by_cases unchanged : (erase r old).eval a = true
    · refine ⟨a,model,(CNF.eval_eq_true_iff ..).mpr fun s hs => ?_⟩
      obtain ⟨src,seen,rfl⟩ := List.mem_map.mp hs
      by_cases same : src = r
      · simpa [replace,same] using unchanged
      · simpa [replace,same] using (CNF.eval_eq_true_iff ..).mp all src seen
    · by_cases hr : r ∈ f
      · obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp all r hr)
        have same : l = old := by
          by_contra different
          exact unchanged ((Clause.eval_eq_true_iff ..).mpr
            ⟨l,List.mem_filter.mpr ⟨hl,by simp [different]⟩,on⟩)
        have oldOn : a old.1 = old.2 := same ▸ on
        let pins := (watch f r).filter fun k => k.eval a
        have hold (k : Literal Nat) (hk : k ∈ pins) : a k.1 = k.2 :=
          (Literal.eval_eq_true_iff a k).mp (List.mem_filter.mp hk).2
        have live := (viable_exact binary pins).mpr ⟨a,model,hold⟩
        obtain ⟨self,preserve⟩ := transfers_iff.mp transfer
        have extendible : extend (build base) fresh pins = true := by
          refine Bool.and_eq_true_iff.mpr ⟨self,List.all_eq_true.mpr fun k hk => ?_⟩
          exact preserve k (List.mem_filter.mp hk).1 (compatible_of_model binary model oldOn (hold k hk))
        rw [extend_exact binary live] at extendible
        obtain ⟨b,binaryModel,fit⟩ := (viable_exact binary (fresh :: pins)).mp extendible
        refine ⟨b,binaryModel,(CNF.eval_eq_true_iff ..).mpr fun s hs => ?_⟩
        obtain ⟨src,seen,rfl⟩ := List.mem_map.mp hs
        by_cases eq : src = r
        · simp only [replace,eq,beq_self_eq_true,ite_true]
          exact (Clause.eval_eq_true_iff ..).mpr ⟨fresh,kept,fit fresh (by simp)⟩
        · obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp all src seen)
          have srcPort : src ∈ f.filter (· != r) := List.mem_filter.mpr ⟨seen,by simp [eq]⟩
          have kPort : k ∈ watch f r := List.mem_flatten.mpr ⟨src,srcPort,hk⟩
          have kPin : k ∈ pins := List.mem_filter.mpr ⟨kPort,(Literal.eval_eq_true_iff a k).mpr yes⟩
          simpa [replace,eq] using (Clause.eval_eq_true_iff b src).mpr
            ⟨k,hk,fit k (List.mem_cons_of_mem _ kPin)⟩
      · refine ⟨a,model,(CNF.eval_eq_true_iff ..).mpr fun s hs => ?_⟩
        obtain ⟨src,seen,rfl⟩ := List.mem_map.mp hs
        have different : src ≠ r := fun same => hr (same ▸ seen)
        simpa [replace,different] using (CNF.eval_eq_true_iff ..).mp all src seen

theorem step_exact {base f out : CNF Nat} (binary : ∀ s ∈ base, s.length ≤ 2)
    (made : step (build base) f = some out) : Model base out ↔ Model base f := by
  obtain ⟨⟨r,old⟩,picked,rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨_,_,fresh,kept,transfer⟩ := deletion_spec picked
  exact replacement_exact binary kept transfer

theorem replace_sublist (r : Clause Nat) (old : Literal Nat) (s : Clause Nat) :
    (replace r old s).Sublist s := by
  by_cases same : s = r
  · subst s
    simp [replace,erase]
  · simp [replace,same]

private theorem mapped_size (g : Clause Nat → Clause Nat) (subset : ∀ s, (g s).Sublist s) (f : CNF Nat) :
    (f.map g).flatten.length ≤ f.flatten.length ∧
      ((f.map g).flatten.length = f.flatten.length → ∀ s ∈ f, g s = s) := by
  induction f with
  | nil => simp
  | cons r rest ih =>
    have head := (subset r).length_le
    constructor
    · simpa only [List.map_cons,List.flatten_cons,List.length_append] using Nat.add_le_add head ih.1
    · simp only [List.map_cons,List.flatten_cons,List.length_append]
      intro equal s seen
      rcases List.mem_cons.mp seen with rfl | old
      · exact (subset s).eq_of_length (by have := ih.1; omega)
      · exact ih.2 (by have := ih.1; omega) s old

theorem step_decreases {o : Oracle} {f out : CNF Nat} (made : step o f = some out) :
    out.flatten.length < f.flatten.length := by
  obtain ⟨⟨r,old⟩,picked,rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨hr,ho,_⟩ := deletion_spec picked
  have weak := mapped_size (replace r old) (replace_sublist r old) f
  apply lt_of_le_of_ne weak.1
  intro eq
  have same : erase r old = r := by simpa [replace] using weak.2 eq r hr
  have no : old ∉ erase r old := by simp [erase]
  exact no (same.symm ▸ ho)

abbrev Work := Oracle × CNF Nat

def tick (s : Work) : Work :=
  (s.1,(step s.1 s.2).getD s.2)

def close (o : Oracle) (f : CNF Nat) : CNF Nat :=
  (tick^[f.flatten.length + 1] (o,f)).2

private theorem iterate_exact {base : CNF Nat} (binary : ∀ s ∈ base, s.length ≤ 2)
    (f : CNF Nat) (n : Nat) :
    let w := tick^[n] (build base,f)
    w.1 = build base ∧ (Model base w.2 ↔ Model base f) := by
  induction n generalizing f with
  | zero => exact ⟨rfl,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : step (build base) f with
    | none => simpa only [tick,h,Option.getD_none] using ih f
    | some out =>
      have law := ih out
      simp only [tick,h,Option.getD_some]
      exact ⟨law.1,law.2.trans (step_exact binary h)⟩

theorem close_exact {base f : CNF Nat} (binary : ∀ s ∈ base, s.length ≤ 2) :
    Model base (close (build base) f) ↔ Model base f :=
  (iterate_exact binary f (f.flatten.length + 1)).2

private theorem enough (o : Oracle) (f : CNF Nat) {n : Nat} (fuel : f.flatten.length < n) :
    step o (tick^[n] (o,f)).2 = none := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : step o f with
    | none =>
      have fixed : tick (o,f) = (o,f) := by simp [tick,h]
      simpa only [fixed,Function.iterate_fixed fixed] using h
    | some out =>
      have next : tick (o,f) = (o,out) := by simp [tick,h]
      rw [next]
      exact ih out (by have := step_decreases h; omega)

theorem close_fixed (o : Oracle) (f : CNF Nat) : step o (close o f) = none :=
  enough o f (Nat.lt_succ_self _)

theorem close_of_fixed {o : Oracle} {f : CNF Nat} (fixed : step o f = none) : close o f = f := by
  have noChange : tick (o,f) = (o,f) := by simp [tick,fixed]
  unfold close
  rw [Function.iterate_fixed noChange]

private theorem iterate_width (o : Oracle) (n limit : Nat) {f : CNF Nat}
    (width : ∀ s ∈ f, s.length ≤ limit) :
    ∀ s ∈ (tick^[n] (o,f)).2, s.length ≤ limit := by
  induction n generalizing f with
  | zero => simpa only [Function.iterate_zero,id_eq] using width
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : step o f with
    | none => simpa only [tick,h,Option.getD_none] using ih width
    | some out =>
      have next : tick (o,f) = (o,out) := by simp [tick,h]
      rw [next]
      obtain ⟨⟨r,l⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
      apply ih
      intro s hs
      obtain ⟨source,seen,rfl⟩ := List.mem_map.mp hs
      exact (replace_sublist r l source).length_le.trans (width _ seen)

theorem close_width {o : Oracle} {f : CNF Nat} {limit : Nat} (width : ∀ s ∈ f, s.length ≤ limit) :
    ∀ s ∈ close o f, s.length ≤ limit :=
  iterate_width o (f.flatten.length + 1) limit width

def run (cap : Nat) (o : Oracle) (f : CNF Nat) : Option Bool :=
  ChoiceComponents.run cap o (close o f)

theorem run_exact {cap : Nat} {base f : CNF Nat} {b : Bool}
    (binary : ∀ s ∈ base, s.length ≤ 2) (found : run cap (build base) f = some b) :
    b = true ↔ Model base f :=
  (ChoiceComponents.run_exact binary found).trans (close_exact binary)

theorem run_total {cap : Nat} {o : Oracle} {f : CNF Nat}
    (bounded : ChoiceComponents.sizesOK cap (ChoiceComponents.plan o
      (ChoiceComponents.domains o (close o f))) = true) : (run cap o f).isSome = true :=
  ChoiceComponents.run_total bounded

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance
