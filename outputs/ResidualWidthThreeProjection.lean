import ResidualContextualBinaryNative

namespace CanonicalResidual.WidthThreeProjection

open Cslib.Logic.PL
open BoundedPivot (Input outsideRows phase)

def reducedPhase (p : Input) (b : Bool) : CNF Nat := (phase p b).dedup

def raw (p : Input) : CNF Nat := outsideRows p ++
  HornPair.clean (PairProjection.disjoin (reducedPhase p false) (reducedPhase p true))

theorem dedup_eval (f : CNF Nat) (a : Nat → Bool) : CNF.eval a f.dedup = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem raw_eval (p : Input) (a : Nat → Bool) : (raw p).eval a = (BoundedPivot.output p).eval a := by
  rw [Bool.eq_iff_iff]
  simp only [raw,BoundedPivot.output,BoundedPivot.summary,CNF.eval_append,Bool.and_eq_true]
  change (_ ∧ (HornPair.clean (PairProjection.disjoin (reducedPhase p false) (reducedPhase p true))).eval a = true) ↔
    (_ ∧ (HornPair.clean (PairProjection.disjoin (phase p false) (phase p true))).eval a = true)
  simp only [HornPair.clean_eval,PairProjection.disjoin_eval,reducedPhase,dedup_eval]

theorem raw_subset (p : Input) : raw p ⊆ BoundedPivot.output p := by
  intro r hr
  rcases List.mem_append.mp hr with outside | inside
  · exact List.mem_append.mpr (.inl outside)
  · apply List.mem_append.mpr ∘ Or.inr
    obtain ⟨body,inBody,rfl⟩ := List.mem_map.mp inside
    obtain ⟨a,leftMem,tail⟩ := List.mem_flatMap.mp inBody
    obtain ⟨b,rightMem,rfl⟩ := List.mem_map.mp tail
    exact List.mem_map.mpr ⟨a ++ b,List.mem_flatMap.mpr
      ⟨a,List.mem_dedup.mp leftMem,List.mem_map.mpr ⟨b,List.mem_dedup.mp rightMem,rfl⟩⟩,rfl⟩

theorem raw_count (p : Input) : (raw p).length = (outsideRows p).length +
    (reducedPhase p false).length * (reducedPhase p true).length := by
  simp only [raw,List.length_append,HornPair.clean,List.length_map,PairProjection.disjoin_length]

def clean (f : CNF Nat) : CNF Nat := (GuardSupport.SourceProjection.tidy f).dedup

theorem clean_eval (f : CNF Nat) (a : Nat → Bool) : (clean f).eval a = f.eval a := by
  rw [clean,dedup_eval,GuardSupport.SourceProjection.tidy_eval]

theorem clean_literals (f : CNF Nat) : (clean f).flatten ⊆ f.flatten := by
  intro l hl
  obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact List.mem_flatten.mpr ⟨q,(List.mem_filter.mp hq).1,List.mem_dedup.mp hit⟩

def short (r : Clause Nat) : Bool := decide (r.length ≤ 3)

def subsumes (p : Clause Nat × Clause Nat) : Bool := p.1.all p.2.contains

theorem subsumes_exact {r s : Clause Nat} : subsumes (r,s) = true ↔ r ⊆ s := by
  simp only [subsumes,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun h _ hx => h _ hx,fun h _ hx => h hx⟩

def discard (f : CNF Nat) (r : Clause Nat) : Bool := !short r &&
  f.any (fun witness => short witness && subsumes (witness,r))

def prune (f : CNF Nat) : CNF Nat := f.filter fun r => !discard f r

theorem prune_eval (f : CNF Nat) (a : Nat → Bool) : (prune f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro model r hr
    cases check : discard f r with
    | false => exact model r (List.mem_filter.mpr ⟨hr,by simp [check]⟩)
    | true =>
      have someShort := (Bool.and_eq_true_iff.mp check).2
      obtain ⟨w,hw,checked⟩ := List.any_eq_true.mp someShort
      obtain ⟨small,covers⟩ := Bool.and_eq_true_iff.mp checked
      have kept : w ∈ prune f := List.mem_filter.mpr ⟨hw,by simp [discard,small]⟩
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp (model w kept)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,subsumes_exact.mp covers hl,truth⟩
  · intro model r hr
    exact model r (List.mem_filter.mp hr).1

def candidate (p : Input) : CNF Nat := prune (clean (raw p))

theorem candidate_exact (p : Input) (a : Nat → Bool) :
    (candidate p).eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true := by
  rw [candidate,prune_eval,clean_eval,raw_eval]
  exact BoundedPivot.output_exact p a

theorem candidate_nodup (p : Input) : (candidate p).Nodup :=
  (List.nodup_dedup _).sublist List.filter_sublist

theorem candidate_literals (p : Input) : (candidate p).flatten ⊆ (BoundedPivot.output p).flatten := by
  intro l hl
  obtain ⟨r,hr,found⟩ := List.mem_flatten.mp hl
  have retained := List.mem_flatten.mpr ⟨r,(List.mem_filter.mp hr).1,found⟩
  obtain ⟨s,hs,inner⟩ := List.mem_flatten.mp (clean_literals _ retained)
  exact List.mem_flatten.mpr ⟨s,raw_subset p hs,inner⟩

theorem candidate_scope (p : Input) {l : Literal Nat} (seen : l ∈ (candidate p).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2 := by
  have old := candidate_literals p seen
  refine ⟨BoundedPivot.output_literals old,fun eq => ?_⟩
  obtain ⟨r,hr,hrl⟩ := List.mem_flatten.mp old
  have used : l.1 ∈ (BoundedPivot.output p).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hrl⟩
  exact BoundedPivot.output_notMem p (eq ▸ used)

def accepts (p : Input) : Bool := (candidate p).all short

theorem accepts_exact {p : Input} : accepts p = true ↔ ∀ r ∈ candidate p, r.length ≤ 3 := by
  simp [accepts,short,List.all_eq_true]

theorem accepts_old {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3)
    (test : BoundedPivot.admissible p = true) : accepts p = true := by
  apply accepts_exact.mpr
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp hr).1)
  have present : s ∈ BoundedPivot.output p := raw_subset p (List.mem_filter.mp hs).1
  exact (List.dedup_sublist s).length_le.trans ((BoundedPivot.output_row_cases test present).elim (wide s) id)

end CanonicalResidual.WidthThreeProjection

#print axioms CanonicalResidual.WidthThreeProjection.candidate_exact
#print axioms CanonicalResidual.WidthThreeProjection.accepts_old
