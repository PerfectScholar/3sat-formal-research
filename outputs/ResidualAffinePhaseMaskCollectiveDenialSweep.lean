import ResidualAffinePhaseMaskCollectiveDenialKeys

/-! Delete only against witnesses still present at the time of the check. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (deny deny_exact)
open AffineRelativeBasis (holds_append)
open SharedAffineDenialReplay (Book build Covers)

def Removable (F : Equations) (c : Row) (f : CNF Nat) : Prop := HasCover (deny c ++ F) f

theorem removable_mono {F : Equations} {c : Row} {f g : CNF Nat} (subset : f ⊆ g) :
    Removable F c f → Removable F c g := hasCover_mono subset

def remove (F : Equations) (c : Row) (others : CNF Nat) : Bool :=
  detects (build (deny c ++ F),others)

theorem remove_exact {F : Equations} {c : Row} {f : CNF Nat}
    (scope : ∀ d ∈ f, SharedAffineDenialReplay.Covers F d) :
    remove F c f = true ↔ Removable F c f := by
  apply detects_exact
  intro r hr l hl
  have ⟨e,he,loc⟩ := XORSAT.mem_labels.mp (scope r hr l hl)
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ he,loc⟩

theorem removable_exact {F : Equations} {c : Row} {f : CNF Nat} (can : Removable F c f)
    (a : Assignment) (base : F.Holds a) (whole : f.eval a = true) : c.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro denied
  have inside := (holds_append ..).mpr ⟨(deny_exact ..).mpr denied,base⟩
  rcases can with dead | one | two
  · exact dead ⟨a,inside⟩
  · obtain ⟨r,hr,fails⟩ := one
    exact Bool.false_ne_true ((fails a inside).symm.trans ((CNF.eval_eq_true_iff ..).mp whole r hr))
  · obtain ⟨r,hr,s,hs,cover⟩ := two
    rcases cover a inside with off | off
    · exact Bool.false_ne_true (off.symm.trans ((CNF.eval_eq_true_iff ..).mp whole r hr))
    · exact Bool.false_ne_true (off.symm.trans ((CNF.eval_eq_true_iff ..).mp whole s hs))

def sweep (F : Equations) (before : CNF Nat) : CNF Nat → CNF Nat
  | [] => []
  | c::tail =>
    if remove F c (before ++ tail) then sweep F before tail
    else c :: sweep F (c::before) tail

theorem sweep_sublist (F : Equations) (before todo : CNF Nat) : (sweep F before todo).Sublist todo := by
  induction todo generalizing before with
  | nil => exact .slnil
  | cons c cs ih =>
    unfold sweep
    split
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

private theorem eval_reorder (a : Assignment) (c : Row) (before rest : CNF Nat) :
    CNF.eval a (before ++ c::rest) = true ↔ CNF.eval a ((c::before) ++ rest) = true := by
  simp only [CNF.eval_eq_true_iff,List.forall_mem_append,List.forall_mem_cons]
  tauto

theorem sweep_exact {F : Equations} {before todo : CNF Nat}
    (scope : ∀ d ∈ before ++ todo, SharedAffineDenialReplay.Covers F d) (a : Assignment) (base : F.Holds a) :
    CNF.eval a (before ++ sweep F before todo) = true ↔ CNF.eval a (before ++ todo) = true := by
  induction todo generalizing before with
  | nil => rfl
  | cons c cs ih =>
    have rest (d : Row) (hd : d ∈ before ++ cs) : SharedAffineDenialReplay.Covers F d := by
      apply scope d
      rcases List.mem_append.mp hd with prior | later
      · exact List.mem_append_left _ prior
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ later)
    have updated (d : Row) (hd : d ∈ (c::before) ++ cs) : SharedAffineDenialReplay.Covers F d := by
      apply scope d
      have : d ∈ before ++ c::cs := by simpa [List.mem_append,List.mem_cons,or_comm,or_left_comm,or_assoc] using hd
      exact this
    by_cases removeIt : remove F c (before ++ cs) = true
    · rw [sweep,ite_eq_left removeIt,ih rest]
      have law := removable_exact ((remove_exact rest).mp removeIt) a base
      simp only [CNF.eval_eq_true_iff,List.forall_mem_append,List.forall_mem_cons] at law ⊢
      exact ⟨fun ⟨left,right⟩ => ⟨left,law ⟨left,right⟩,right⟩,fun ⟨left,_,right⟩ => ⟨left,right⟩⟩
    · rw [sweep,ite_eq_right removeIt,eval_reorder,ih updated,← eval_reorder]

def Stable (F : Equations) (f : CNF Nat) : Prop :=
  ∀ before c after, f = before ++ c::after → ¬ Removable F c (before ++ after)

private theorem sweep_survivor {F : Equations} {before todo pre : CNF Nat} {c : Row} {post : CNF Nat}
    (scope : ∀ d ∈ before ++ todo, SharedAffineDenialReplay.Covers F d)
    (splitAt : sweep F before todo = pre ++ c::post) :
    ¬ Removable F c (before ++ pre ++ post) := by
  induction todo generalizing before pre c post with
  | nil =>
    have impossible : ([] : CNF Nat) = pre ++ c::post := splitAt
    cases pre <;> simp at impossible
  | cons r rs ih =>
    have names (d : Row) (hd : d ∈ before ++ rs) : SharedAffineDenialReplay.Covers F d := by
      apply scope d
      rcases List.mem_append.mp hd with keep | todo
      · exact List.mem_append_left _ keep
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ todo)
    by_cases hit : remove F r (before ++ rs) = true
    · exact ih names (by simpa [sweep,hit] using splitAt)
    · rw [sweep,ite_eq_right hit] at splitAt
      cases pre with
      | nil =>
        obtain ⟨same,tail⟩ := List.cons.inj splitAt
        subst c
        subst post
        intro cover
        apply hit
        apply (remove_exact names).mpr
        apply removable_mono _ cover
        intro d hd
        rcases List.mem_append.mp hd with keep | tail
        · simpa using List.mem_append_left rs keep
        · exact List.mem_append_right _ ((sweep_sublist F (r::before) rs).subset tail)
      | cons d pre =>
        obtain ⟨same,tail⟩ := List.cons.inj splitAt
        subst d
        have updated (d : Row) (hd : d ∈ (r::before) ++ rs) : SharedAffineDenialReplay.Covers F d := by
          apply scope d
          simpa [List.mem_append,List.mem_cons,or_comm,or_left_comm,or_assoc] using hd
        exact fun covered => ih updated tail (removable_mono
          (fun _ h => by simpa [List.mem_append,List.mem_cons,or_comm,or_left_comm] using h) covered)

private theorem sweep_fixed {F : Equations} {before todo : CNF Nat}
    (scope : ∀ d ∈ before ++ todo, SharedAffineDenialReplay.Covers F d)
    (blocked : ∀ pre c post, todo = pre ++ c::post → ¬ Removable F c (before ++ pre ++ post)) :
    sweep F before todo = todo := by
  induction todo generalizing before with
  | nil => rfl
  | cons r rs ih =>
    have names (d : Row) (hd : d ∈ before ++ rs) : SharedAffineDenialReplay.Covers F d := by
      apply scope d
      rcases List.mem_append.mp hd with keep | tail
      · exact List.mem_append_left _ keep
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ tail)
    have no : ¬ remove F r (before ++ rs) = true := fun yes =>
      blocked [] r rs rfl (by simpa using (remove_exact names).mp yes)
    rw [sweep,ite_eq_right no]
    congr 1
    apply ih
    · intro d hd
      apply scope d
      simpa [List.mem_append,List.mem_cons,or_comm,or_left_comm,or_assoc] using hd
    · intro pre c post eq found
      apply blocked (r::pre) c post (by simp [eq])
      exact removable_mono (fun _ h => by simpa [List.mem_append,List.mem_cons,or_comm,or_left_comm] using h) found

def contract (q : Query) : Query := (q.1,sweep (SeedBinary.extend q) [] q.2)

theorem contract_sublist (q : Query) : (contract q).2.Sublist q.2 := sweep_sublist ..

theorem contract_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (contract q) a ↔ AffineUnitPropagation.Holds q a := by
  have names (r : Row) (hr : r ∈ ([] : CNF Nat) ++ q.2) : SharedAffineDenialReplay.Covers (SeedBinary.extend q) r :=
    fun l hl => SeedBinary.ordinary_named (by simpa using hr) hl
  exact ⟨fun ⟨base,rest⟩ => ⟨base,(sweep_exact names a ((SeedBinary.extend_holds ..).mpr base)).mp rest⟩,
    fun ⟨base,rest⟩ => ⟨base,(sweep_exact names a ((SeedBinary.extend_holds ..).mpr base)).mpr rest⟩⟩

theorem hasCover_equiv {F G : Equations} (same : ∀ a : Assignment, F.Holds a ↔ G.Holds a) (rows : CNF Nat) :
    HasCover F rows ↔ HasCover G rows := by
  have live : XORSAT.Satisfiable F ↔ XORSAT.Satisfiable G := exists_congr same
  have whole (c : Row) : Whole F c ↔ Whole G c :=
    ⟨fun h a model => h a ((same a).mpr model),fun h a model => h a ((same a).mp model)⟩
  have pair (c d : Row) : CoverTwo F c d ↔ CoverTwo G c d :=
    ⟨fun h a model => h a ((same a).mpr model),fun h a model => h a ((same a).mp model)⟩
  simp only [HasCover,live,whole,pair]

private theorem extend_remove (q : Query) (c : Row) (rows : CNF Nat) :
    Removable (SeedBinary.extend q) c rows ↔ Removable q.1 c rows := by
  apply hasCover_equiv
  intro a
  rw [holds_append,holds_append,SeedBinary.extend_holds]

theorem contract_stable (q : Query) : Stable q.1 (contract q).2 := by
  intro before c after splitAt explanation
  have names (r : Row) (hr : r ∈ ([] : CNF Nat) ++ q.2) : SharedAffineDenialReplay.Covers (SeedBinary.extend q) r :=
    fun l hl => SeedBinary.ordinary_named (by simpa using hr) hl
  exact sweep_survivor names splitAt ((extend_remove q c _).mpr explanation)

theorem contract_fixed_iff (q : Query) : contract q = q ↔ Stable q.1 q.2 := by
  constructor
  · intro same
    simpa only [same] using contract_stable q
  · intro stable
    have names (r : Row) (hr : r ∈ ([] : CNF Nat) ++ q.2) : SharedAffineDenialReplay.Covers (SeedBinary.extend q) r :=
      fun l hl => SeedBinary.ordinary_named (by simpa using hr) hl
    have same := sweep_fixed names (fun before c after eq no =>
      stable before c after eq ((extend_remove q c _).mp (by simpa using no)))
    exact Prod.ext rfl same

theorem contract_idempotent (q : Query) : contract (contract q) = contract q :=
  (contract_fixed_iff _).mpr (contract_stable q)

abbrev SweepState := CNF Nat × CNF Nat

def tick (F : Equations) (s : SweepState) (c : Row) : SweepState :=
  let rest := s.2.drop 1
  (if remove F c (s.1 ++ rest) then s.1 else c::s.1,rest)

theorem fold_replays (F : Equations) (before todo : CNF Nat) :
    todo.foldl (tick F) (before,todo) = ((sweep F before todo).reverse ++ before,[]) := by
  induction todo generalizing before with
  | nil => simp [sweep]
  | cons r rest ih =>
    by_cases verdict : remove F r (before ++ rest) = true
    · simp [tick,sweep,verdict,ih]
    · simp [tick,sweep,verdict,ih,List.reverse_cons,List.append_assoc]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial
