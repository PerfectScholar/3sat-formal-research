import ResidualWidePairOneRowAbsorption

/-! Reify all absent pairs of a closed support relation as binary clauses.
Each path-deletion pass becomes one-row consequence generation over the
previous reification, so the final relation is already binary-realizable. -/
namespace CanonicalResidual.WidePairSupport.Reification

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width check_model)
open TwoClauseConsequences (wideRows compatible_from_model)
open TwoWideBinaryClosure.Cached (Lit Family Support letters letters_mem)
open OneRowAbsorption (ready Consequence fixed_subset_close seed_model_iff ready_append_iff)

set_option maxHeartbeats 1900000
set_option maxRecDepth 16500

def alphabet (f : CNF Nat) : Clause Nat := letters (wideRows f)

def allPairs (scope : Clause Nat) : Family := scope.flatMap fun l => scope.map (l,·)

def ban (e : Support) : Clause Nat := [e.1.negate,e.2.negate]

def blocks (scope : Clause Nat) (edges : Family) : CNF Nat :=
  ((allPairs scope).filter fun e => !edges.contains e).map ban

def attach (f : CNF Nat) (edges : Family) : CNF Nat := f ++ blocks (alphabet f) edges

def compile (f : CNF Nat) : CNF Nat := attach f (ready f)

theorem allPairs_mem {scope : Clause Nat} {e : Support} :
    e ∈ allPairs scope ↔ e.1 ∈ scope ∧ e.2 ∈ scope := by
  rcases e with ⟨l,r⟩
  simp [allPairs,List.mem_flatMap]

theorem blocks_mem {scope : Clause Nat} {edges : Family} {q : Clause Nat} :
    q ∈ blocks scope edges ↔ ∃ e : Support, e.1 ∈ scope ∧ e.2 ∈ scope ∧ e ∉ edges ∧ ban e = q := by
  simp only [blocks,List.mem_map,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,allPairs_mem]
  constructor
  · rintro ⟨e,⟨⟨left,right⟩,absent⟩,rfl⟩
    exact ⟨e,left,right,fun used => absent (List.contains_iff_mem.mpr used),rfl⟩
  · rintro ⟨e,left,right,absent,rfl⟩
    exact ⟨e,⟨⟨left,right⟩,fun yes => absent (List.contains_iff_mem.mp yes)⟩,rfl⟩

theorem blocks_width (scope : Clause Nat) (edges : Family) : ∀ q ∈ blocks scope edges, q.length ≤ 2 := by
  intro q used
  obtain ⟨e,_,_,_,rfl⟩ := blocks_mem.mp used
  exact Nat.le_refl 2

theorem blocks_bound (scope : Clause Nat) (edges : Family) : (blocks scope edges).length ≤ scope.length^2 := by
  rw [blocks,List.length_map]
  have total : (allPairs scope).length = scope.length^2 := by
    simp [allPairs,List.length_flatMap,pow_two]
  exact List.filter_sublist.length_le.trans_eq total

theorem named_blocks_bound (f : CNF Nat) (edges : Family) :
    (blocks (alphabet f) edges).length ≤ (2*f.numVars)^2 := by
  have inside : alphabet f ⊆ GuardImplicationTable.vertices f := by
    intro l used
    obtain ⟨r,row,seen⟩ := letters_mem.mp used
    exact (GuardImplicationTable.vertices_mem f l).mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp row).1,l.2,by simpa using seen⟩)
  have unique : (alphabet f).Nodup := List.nodup_dedup _
  have size := unique.length_le_of_subset inside
  rw [GuardImplicationTable.vertices_size] at size
  exact (blocks_bound ..).trans (Nat.pow_le_pow_left (by omega) 2)

theorem base_append {f extra : CNF Nat} (small : ∀ r ∈ extra, r.length ≤ 2) :
    base (f ++ extra) = base f ++ extra := by
  rw [base,List.filter_append]
  exact congrArg (base f ++ ·) (List.filter_eq_self.mpr fun r used => decide_eq_true (small r used))

theorem wide_append {f extra : CNF Nat} (small : ∀ r ∈ extra, r.length ≤ 2) :
    wideRows (f ++ extra) = wideRows f := by
  rw [wideRows,List.filter_append]
  have none : extra.filter (fun r => decide (2 < r.length)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used bigger
    exact Nat.not_lt.mpr (small r used) (of_decide_eq_true bigger)
  rw [none,List.append_nil]
  rfl

private theorem flipped (a : Nat → Bool) (l : Lit) :
    a l.negate.1 = l.negate.2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [Std.Sat.Literal.negate,h]

private theorem ban_eval (a : Nat → Bool) (e : Support) : (ban e).eval a = true ↔
    ¬ (a e.1.1 = e.1.2 ∧ a e.2.1 = e.2.2) := by
  simp only [ban,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,
    Literal.eval_eq_true_iff,flipped,not_and_or,Ne]

theorem blocks_eval_iff (scope : Clause Nat) (edges : Family) (a : Nat → Bool) :
    (blocks scope edges).eval a = true ↔ Covers scope a edges := by
  constructor
  · intro bans l hl r hr yesL yesR
    by_contra absent
    have listed : ban (l,r) ∈ blocks scope edges := blocks_mem.mpr ⟨(l,r),hl,hr,absent,rfl⟩
    exact (ban_eval a (l,r)).mp ((CNF.eval_eq_true_iff ..).mp bans _ listed) ⟨yesL,yesR⟩
  · intro cover
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q listed
    obtain ⟨e,left,right,absent,rfl⟩ := blocks_mem.mp listed
    exact (ban_eval a e).mpr fun ⟨yesL,yesR⟩ => absent (cover _ left _ right yesL yesR)

theorem frame_attach_iff (f : CNF Nat) (edges : Family) (a : Nat → Bool) :
    (base (attach f edges)).eval a = true ↔ (base f).eval a = true ∧ Covers (alphabet f) a edges := by
  rw [attach,base_append (blocks_width (alphabet f) edges),CNF.eval_append,Bool.and_eq_true_iff,blocks_eval_iff]

private theorem prep_context (f : CNF Nat) : (prepare f).2.1 = (wideRows f,alphabet f) := rfl

private theorem ready_scoped {f : CNF Nat} {e : Support} (used : e ∈ ready f) :
    e.1 ∈ alphabet f ∧ e.2 ∈ alphabet f := by
  obtain ⟨left,right,_⟩ := seed_model_iff.mp ((close_sublist _ _).subset used)
  exact ⟨left,right⟩

theorem ready_subset_of_frames {f g : CNF Nat} (wide : wideRows f = wideRows g)
    (models : ∀ a : Nat → Bool, (base f).eval a = true → (base g).eval a = true) : ready f ⊆ ready g := by
  have ctx : (prepare f).2.1 = (prepare g).2.1 := by rw [prep_context,prep_context,alphabet,alphabet,wide]
  have stable : step (prepare g).2.1 (ready f) = ready f :=
    ctx ▸ close_fixed (prepare f).2.1 (prepare f).2.2
  refine fixed_subset_close (seed := (prepare g).2.2) stable (fun e used => ?_) (fun e used => ?_)
  · have original : e.1 ∈ (prepare f).2.1.2 ∧ e.2 ∈ (prepare f).2.1.2 := ready_scoped used
    exact ctx ▸ original
  · obtain ⟨left,right,a,model,yesL,yesR⟩ := seed_model_iff.mp ((close_sublist _ _).subset used)
    exact seed_model_iff.mpr ⟨wide ▸ left,wide ▸ right,a,models a model,yesL,yesR⟩

private theorem ready_append_all {f extra : CNF Nat} (short : ∀ q ∈ extra, q.length ≤ 2)
    (entails : ∀ q ∈ extra, ∃ r ∈ wideRows f, Consequence f r q) (e : Support) :
    e ∈ ready (f ++ extra) ↔ e ∈ ready f := by
  induction extra generalizing f with
  | nil => simp
  | cons q rest ih =>
    have qShort := short q (by simp)
    have singletonShort : ∀ r ∈ [q], r.length ≤ 2 := fun r rq => (List.mem_singleton.mp rq).symm ▸ qShort
    obtain ⟨r,row,proof⟩ := entails q (by simp)
    rw [show f ++ q :: rest = (f ++ [q]) ++ rest by simp]
    rw [ih (fun c used => short c (List.mem_cons_of_mem _ used)) ?_,ready_append_iff row qShort proof]
    intro c used
    obtain ⟨w,seen,pays⟩ := entails c (List.mem_cons_of_mem _ used)
    refine ⟨w,(wide_append singletonShort).symm ▸ seen,fun a model holds => ?_⟩
    rw [base_append singletonShort,CNF.eval_append,Bool.and_eq_true_iff] at model
    exact pays a model.1 holds

theorem after_step_entails {f : CNF Nat} {edges : Family} {q : Clause Nat}
    (listed : q ∈ blocks (alphabet f) (step (prepare f).2.1 edges)) :
    ∃ r ∈ wideRows (attach f edges), Consequence (attach f edges) r q := by
  obtain ⟨e,hl,hr,deleted,rfl⟩ := blocks_mem.mp listed
  have sameWide : wideRows (attach f edges) = wideRows f := wide_append (blocks_width (alphabet f) edges)
  by_cases old : e ∈ edges
  · have unsupported : ¬ ∀ r ∈ wideRows f, ∃ c ∈ r,(e.1,c) ∈ edges ∧ (e.2,c) ∈ edges :=
      fun all => deleted ((step_mem hl hr).mpr ⟨old,all⟩)
    push Not at unsupported
    obtain ⟨r,used,unsupported⟩ := unsupported
    refine ⟨r,sameWide.symm ▸ used,fun a model holds => (ban_eval a e).mpr ?_⟩
    rintro ⟨yesL,yesR⟩
    have cover := ((frame_attach_iff f edges a).mp model).2
    obtain ⟨c,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp holds
    have visible : c ∈ alphabet f := letters_mem.mpr ⟨r,used,seen⟩
    exact unsupported c seen (cover _ hl c visible yesL yes) (cover _ hr c visible yesR yes)
  · obtain ⟨r,used,_⟩ := letters_mem.mp hl
    refine ⟨r,sameWide.symm ▸ used,fun a model _ => (ban_eval a e).mpr ?_⟩
    rintro ⟨yesL,yesR⟩
    exact old (((frame_attach_iff f edges a).mp model).2 _ hl _ hr yesL yesR)

theorem ready_reify_step_iff (f : CNF Nat) (edges : Family) (e : Support) :
    e ∈ ready (attach f (step (prepare f).2.1 edges)) ↔ e ∈ ready (attach f edges) := by
  let next := step (prepare f).2.1 edges
  let added := blocks (alphabet f) next
  let before := attach f edges
  let after := attach f next
  let both := before ++ added
  have short := blocks_width (alphabet f) next
  have wideBoth : wideRows both = wideRows after := by
    rw [show wideRows both = wideRows before from wide_append short]
    exact (wide_append (blocks_width (alphabet f) edges)).trans (wide_append short).symm
  have frames (a : Nat → Bool) : (base both).eval a = true ↔ (base after).eval a = true := by
    change (base (before ++ added)).eval a = true ↔ (base after).eval a = true
    rw [base_append short,CNF.eval_append,Bool.and_eq_true_iff,frame_attach_iff,frame_attach_iff,blocks_eval_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun l hl r hr yesL yesR =>
      (step_sublist ..).subset (h.2 l hl r hr yesL yesR)⟩,h.2⟩⟩
  have same : e ∈ ready after ↔ e ∈ ready both := ⟨
    fun h => ready_subset_of_frames wideBoth.symm (fun a => (frames a).mpr) h,
    fun h => ready_subset_of_frames wideBoth (fun a => (frames a).mp) h⟩
  exact same.trans (ready_append_all short (fun _ used => after_step_entails used) e)

theorem initial_frame (f : CNF Nat) (a : Nat → Bool) :
    (base (attach f (prepare f).2.2)).eval a = true ↔ (base f).eval a = true := by
  rw [frame_attach_iff]
  exact ⟨And.left,fun model => ⟨model,fun l hl r hr yesL yesR =>
    seed_model_iff.mpr ⟨hl,hr,a,model,yesL,yesR⟩⟩⟩

theorem ready_reify_iter_iff (f : CNF Nat) (i : Nat) (e : Support) :
    e ∈ ready (attach f ((step (prepare f).2.1)^[i] (prepare f).2.2)) ↔ e ∈ ready f := by
  induction i with
  | zero =>
    have sameWide : wideRows (attach f (prepare f).2.2) = wideRows f :=
      wide_append (blocks_width (alphabet f) (prepare f).2.2)
    exact ⟨fun h => ready_subset_of_frames sameWide (fun a => (initial_frame f a).mp) h,
      fun h => ready_subset_of_frames sameWide.symm (fun a => (initial_frame f a).mpr) h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (ready_reify_step_iff ..).trans ih

theorem ready_compile_iff (f : CNF Nat) (e : Support) : e ∈ ready (compile f) ↔ e ∈ ready f := by
  have asIteration : ready f = (step (prepare f).2.1)^[(prepare f).2.2.length] (prepare f).2.2 :=
    (run_repr ..).1
  have same := ready_reify_iter_iff f (prepare f).2.2.length e
  rw [← asIteration] at same
  exact same

theorem compiled_seed_exact (f : CNF Nat) (e : Support) : e ∈ (prepare (compile f)).2.2 ↔ e ∈ ready f := by
  have sameWide : wideRows (compile f) = wideRows f := wide_append (blocks_width (alphabet f) (ready f))
  constructor
  · intro used
    obtain ⟨left,right,a,model,yesL,yesR⟩ := seed_model_iff.mp used
    rw [sameWide] at left right
    exact ((frame_attach_iff f (ready f) a).mp model).2 _ left _ right yesL yesR
  · intro used
    exact (close_sublist _ _).subset ((ready_compile_iff f e).mpr used)

theorem compiled_pins_exact {f : CNF Nat} {pins : Clause Nat} (scope : pins ⊆ alphabet f) :
    (∃ a : Nat → Bool, (base (compile f)).eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2) ↔
    (base (compile f)).Satisfiable ∧ ∀ l ∈ pins, ∀ r ∈ pins, (l,r) ∈ ready f := by
  let g := compile f
  have sameWide : wideRows g = wideRows f := wide_append (blocks_width (alphabet f) (ready f))
  constructor
  · rintro ⟨a,model,kept⟩
    refine ⟨⟨a,model⟩,fun l hl r hr => (compiled_seed_exact f (l,r)).mp ?_⟩
    exact seed_model_iff.mpr ⟨sameWide.symm ▸ scope hl,sameWide.symm ▸ scope hr,a,model,kept l hl,kept r hr⟩
  · rintro ⟨live,clique⟩
    apply (check_model (base_width g) pins).mp
    have alive : (GuardImplicationTable.build (base g)).1 = false := Bool.eq_false_iff.mpr fun dead =>
      (GuardImplicationTable.conflict_exact (base_width g)).mp dead live
    simp only [ProjectedPins.Shared.check,alive,Bool.not_false,Bool.true_and,List.all_eq_true]
    intro l hl r hr
    obtain ⟨_,_,a,model,yesL,yesR⟩ := seed_model_iff.mp ((compiled_seed_exact f (l,r)).mpr (clique l hl r hr))
    exact compatible_from_model (base_width g) model yesL yesR

theorem same_bans (f : CNF Nat) :
    blocks (alphabet (compile f)) (ready (compile f)) = blocks (alphabet f) (ready f) := by
  have sameScope : alphabet (compile f) = alphabet f :=
    congrArg letters (wide_append (blocks_width (alphabet f) (ready f)))
  unfold blocks
  rw [sameScope]
  congr 1
  apply List.filter_congr
  intro e _
  apply congrArg (!·)
  rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  exact ready_compile_iff f e

theorem compile_inspect_eq (f : CNF Nat) : Capacity.inspect (compile f) = Capacity.inspect f := by
  apply OneRowAbsorption.inspect_eq_of_ready (wide_append (blocks_width (alphabet f) (ready f))) (ready_compile_iff f)
  · intro a model
    exact ((frame_attach_iff f (ready f) a).mp model).1
  · rintro empty ⟨a,model⟩
    have cover : Covers (alphabet f) a (ready f) := by
      simp [alphabet,empty,letters,Covers]
    exact ⟨a,(frame_attach_iff f (ready f) a).mpr ⟨model,cover⟩⟩

theorem compile_eval (f : CNF Nat) (a : Nat → Bool) : (compile f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  change (f ++ blocks (alphabet f) (ready f)).eval a = true ↔ f.eval a = true
  rw [CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨And.left,fun model => ⟨model,?_⟩⟩
  have wide : (wideRows f).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1
  have within : ∀ r ∈ wideRows f, r ⊆ alphabet f := fun r row c seen => letters_mem.mpr ⟨r,row,seen⟩
  have cover : Covers (alphabet f) a (ready f) := close_covers within wide (Capacity.model_seed model).2
  exact (blocks_eval_iff ..).mpr cover

end CanonicalResidual.WidePairSupport.Reification
