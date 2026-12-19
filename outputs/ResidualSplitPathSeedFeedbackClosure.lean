import ResidualSplitPathSeedFeedback

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback

open Cslib.Logic.PL
open TwoTerminal (Names)
open SeedAutarky (Marks markNames trigger)
open SeedBoundary (Context excluded)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices)

theorem outside_mono {ctx : Context} {a b : Marks} (sub : a ⊆ b) :
    outside ctx a ⊆ outside ctx b := by
  intro v hv
  obtain ⟨e,he,third⟩ := List.mem_flatMap.mp hv
  obtain ⟨inIndex,seen⟩ := List.mem_filter.mp he
  have ⟨left,right⟩ : e.1.1 ∈ markNames a ∧ e.1.2 ∈ markNames a := by
    simpa [SeedBoundary.tracedPair,Bool.and_eq_true] using seen
  have larger : markNames a ⊆ markNames b := by
    intro n hn
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hn
    exact List.mem_map_of_mem (sub hl)
  exact List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr
    ⟨inIndex,by simp [SeedBoundary.tracedPair,larger left,larger right]⟩,third⟩

theorem grow_mono {ctx : Context} {a b : Marks} (sub : a ⊆ b) :
    grow ctx a ⊆ grow ctx b := by
  intro q hq
  obtain ⟨live,prior | ⟨r,hr,derived⟩⟩ := grow_mem.mp hq
  · exact grow_mem.mpr ⟨live,.inl (sub prior)⟩
  · obtain ⟨used,fires,all⟩ := forced_exact.mp derived
    obtain ⟨l,hl,opp⟩ := SeedAutarky.trigger_exact.mp fires
    have newFire := SeedAutarky.trigger_exact.mpr ⟨l,hl,sub opp⟩
    apply grow_mem.mpr
    refine ⟨live,.inr ⟨r,hr,forced_exact.mpr ⟨used,newFire,?_⟩⟩⟩
    intro lit atRow
    rcases all lit atRow with (equal | neg) | out
    · exact .inl (.inl equal)
    · exact .inl (.inr (sub neg))
    · exact .inr (outside_mono sub out)

theorem grow_contains {ctx : Context} {seen : Marks} (sub : seen ⊆ ctx.1.2) :
    seen ⊆ grow ctx seen := fun _ h => grow_mem.mpr ⟨sub h,.inl h⟩

private theorem canonical_filter (base : Marks) (test : Lit → Bool) :
    base.filter test = base.filter (base.filter test).contains := by
  apply List.filter_congr
  intro l inBase
  simp [inBase]

private theorem strict_round {ctx : Context} {seen : Marks}
    (canonical : seen = ctx.1.2.filter seen.contains) (changed : grow ctx seen ≠ seen) :
    seen.toFinset.card < (grow ctx seen).toFinset.card := by
  have inside : seen ⊆ ctx.1.2 := fun q h => List.mem_of_mem_filter (canonical ▸ h)
  have includes := grow_contains inside
  have fin : seen.toFinset ⊆ (grow ctx seen).toFinset := fun l h =>
    List.mem_toFinset.mpr (includes (List.mem_toFinset.mp h))
  have same (h : seen.toFinset = (grow ctx seen).toFinset) : grow ctx seen = seen := by
    have filtered : ctx.1.2.filter (grow ctx seen).contains = ctx.1.2.filter seen.contains := by
      apply List.filter_congr
      intro l _
      apply Bool.eq_iff_iff.mpr
      simpa only [List.contains_iff_mem,List.mem_toFinset] using
        (show l ∈ (grow ctx seen).toFinset ↔ l ∈ seen.toFinset from h ▸ Iff.rfl)
    exact (canonical_filter _ _).trans (filtered.trans canonical.symm)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fin,fun h => changed (same h)⟩)

private theorem fixed_after (ctx : Context) (n : Nat) (seen : Marks)
    (canonical : seen = ctx.1.2.filter seen.contains)
    (budget : ctx.1.2.toFinset.card ≤ seen.toFinset.card + n) :
    grow ctx ((grow ctx)^[n] seen) = (grow ctx)^[n] seen := by
  induction n generalizing seen with
  | zero =>
    change grow ctx seen = seen
    by_contra changed
    have lt := strict_round canonical changed
    have cap : (grow ctx seen).toFinset.card ≤ ctx.1.2.toFinset.card :=
      Finset.card_le_card fun _ h => List.mem_toFinset.mpr
        ((grow_sublist ctx seen).subset (List.mem_toFinset.mp h))
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases same : grow ctx seen = seen
    · rw [same,Function.iterate_fixed same n,same]
    · have lt := strict_round canonical same
      exact ih _ (canonical_filter _ _) (by omega)

theorem close_fixed (ctx : Context) (p : Lit) : grow ctx (close ctx p) = close ctx p :=
  fixed_after ctx _ _ (canonical_filter _ _) (by
    have h := List.toFinset_card_le ctx.1.2
    omega)

theorem close_least {ctx : Context} {p : Lit} {target : Marks}
    (start : initial ctx p ⊆ target) (closed : grow ctx target ⊆ target) :
    close ctx p ⊆ target := by
  have each (n : Nat) : (grow ctx)^[n] (initial ctx p) ⊆ target := by
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => closed (grow_mono ih h)
  exact each _

theorem trace_sub_close (f : CNF Nat) (p : Lit) :
    SeedAutarky.trace f p ⊆ close (SeedBoundary.setup f) p := by
  let ctx := SeedBoundary.setup f
  have each (n : Nat) : (SeedAutarky.grow f)^[n] (SeedAutarky.start f p) ⊆
      (grow ctx)^[n] (initial ctx p) := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      intro q h
      obtain ⟨live,prior | ⟨r,hr,derivation⟩⟩ := SeedAutarky.grow_mem.mp h
      · exact grow_mem.mpr ⟨live,.inl (ih prior)⟩
      · obtain ⟨used,fires,all⟩ := SeedAutarky.picks_exact.mp derivation
        obtain ⟨l,hl,neg⟩ := SeedAutarky.trigger_exact.mp fires
        exact grow_mem.mpr ⟨live,.inr ⟨r,hr,forced_exact.mpr ⟨used,
          SeedAutarky.trigger_exact.mpr ⟨l,hl,ih neg⟩,fun t ht => .inl
            ((all t ht).imp id fun h => ih h)⟩⟩⟩
  exact each _

theorem feedback_at_fixed_point {f : CNF Nat} {seed first current next guard : Lit}
    (firstUsed : first ∈ close (SeedBoundary.setup f) seed)
    (currentUsed : current ∈ close (SeedBoundary.setup f) seed)
    (third : PairBoundary.containsThird (PairBoundary.index f) (first.1,current.1) guard.1 = true)
    (rule : [current.negate,next,guard] ∈ f) :
    next ∈ close (SeedBoundary.setup f) seed := by
  let ctx := SeedBoundary.setup f
  let seen := close ctx seed
  have out : guard.1 ∈ outside ctx seen := SeedBoundary.excluded_exact.mpr
    ⟨first.1,List.mem_map_of_mem firstUsed,current.1,List.mem_map_of_mem currentUsed,third⟩
  have flip : current.negate.negate = current := by rcases current with ⟨v,b⟩; cases b <;> rfl
  have live : next ∈ ctx.1.2 := (PinSummary.ExteriorScope.GuardImplicationTable.vertices_mem f next).mpr
    (CNF.mem_vars.mpr ⟨_,rule,next.2,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have fired : trigger seen [current.negate,next,guard] = true :=
    SeedAutarky.trigger_exact.mpr ⟨current.negate,List.mem_cons_self,flip.symm ▸ currentUsed⟩
  have step : next ∈ grow ctx seen := by
    apply grow_mem.mpr
    refine ⟨live,.inr ⟨_,rule,forced_exact.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,fired,?_⟩⟩⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact .inl (.inr (flip.symm ▸ currentUsed))
    · exact .inl (.inl rfl)
    · exact .inr out
  rwa [show grow ctx seen = seen from close_fixed ctx seed] at step

theorem feedback_along_chain {f : CNF Nat} {seed first : Lit} {step guard : Nat → Lit} {n : Nat}
    (firstUsed : first ∈ close (SeedBoundary.setup f) seed)
    (start : step 0 ∈ close (SeedBoundary.setup f) seed)
    (rules : ∀ i < n, PairBoundary.containsThird (PairBoundary.index f) (first.1,(step i).1) (guard i).1 = true ∧
      [(step i).negate,step (i+1),guard i] ∈ f) :
    ∀ i ≤ n, step i ∈ close (SeedBoundary.setup f) seed := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro hi
    have row := rules i (by omega)
    exact feedback_at_fixed_point firstUsed (ih (by omega)) row.1 row.2

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback
