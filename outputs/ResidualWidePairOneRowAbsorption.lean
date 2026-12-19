import ResidualWidePairCapacity

/-! A short consequence of the binary frame and one retained wide row does
not change the closed pair relation or the verdict of the capacity query. -/
namespace CanonicalResidual.WidePairSupport.OneRowAbsorption

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width)
open TwoClauseConsequences (wideRows compatible_from_model)
open TwoWideBinaryClosure.Cached (Lit Family Support letters matrix pairs pair_mem compatible_exact)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def ready (f : CNF Nat) : Family := close (prepare f).2.1 (prepare f).2.2

def Consequence (f : CNF Nat) (r q : Clause Nat) : Prop :=
  ∀ a : Nat → Bool, (base f).eval a = true → r.eval a = true → q.eval a = true

private theorem base_append {f : CNF Nat} {q : Clause Nat} (short : q.length ≤ 2) :
    base (f ++ [q]) = base f ++ [q] := by
  simp [base,List.filter_append,short]

private theorem wide_append {f : CNF Nat} {q : Clause Nat} (short : q.length ≤ 2) :
    wideRows (f ++ [q]) = wideRows f := by
  have notWide : ¬ 2 < q.length := by omega
  simp [wideRows,List.filter_append,notWide]

private theorem prep_context (f : CNF Nat) : (prepare f).2.1 = (wideRows f,letters (wideRows f)) := rfl

private theorem seed_model {f : CNF Nat} {e : Support} {a : Nat → Bool}
    (model : (base f).eval a = true) (left : e.1 ∈ letters (wideRows f)) (right : e.2 ∈ letters (wideRows f))
    (onLeft : a e.1.1 = e.1.2) (onRight : a e.2.1 = e.2.2) : e ∈ (prepare f).2.2 := by
  have live : (GuardImplicationTable.build (base f)).1 = false := Bool.eq_false_iff.mpr fun dead =>
    (GuardImplicationTable.conflict_exact (base_width f)).mp dead ⟨a,model⟩
  unfold prepare
  simp only [live,Bool.false_eq_true,↓reduceIte]
  exact pair_mem.mpr ⟨left,right,(compatible_exact left right).trans
    (compatible_from_model (base_width f) model onLeft onRight)⟩

private theorem seed_live {f : CNF Nat} {e : Support} (used : e ∈ (prepare f).2.2) :
    (prepare f).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro dead
  change (GuardImplicationTable.build (base f)).1 = true at dead
  simp [prepare,dead] at used

theorem seed_model_iff {f : CNF Nat} {e : Support} : e ∈ (prepare f).2.2 ↔
    e.1 ∈ letters (wideRows f) ∧ e.2 ∈ letters (wideRows f) ∧
      ∃ a : Nat → Bool, (base f).eval a = true ∧ a e.1.1 = e.1.2 ∧ a e.2.1 = e.2.2 := by
  constructor
  · intro edge
    have live := seed_live edge
    have mem := edge
    have compat := Capacity.seed_compat live edge
    change (GuardImplicationTable.build (base f)).1 = false at live
    simp only [prepare,live,Bool.false_eq_true,↓reduceIte] at mem
    obtain ⟨left,right,_⟩ := pair_mem.mp mem
    exact ⟨left,right,(compatible_model (base_width f) e.1 e.2).mp compat⟩
  · rintro ⟨left,right,a,model,onLeft,onRight⟩
    exact seed_model model left right onLeft onRight

private theorem closed_model {f : CNF Nat} {e : Support} {r : Clause Nat}
    (used : e ∈ ready f) (row : r ∈ wideRows f) :
    ∃ a : Nat → Bool, (base f).eval a = true ∧ r.eval a = true ∧ a e.1.1 = e.1.2 ∧ a e.2.1 = e.2.2 := by
  let p := (prepare f).2.1
  let seed := (prepare f).2.2
  have seeded {s : Support} (mem : s ∈ ready f) : s ∈ seed := (close_sublist p seed).subset mem
  have compat {l k : Lit} (mem : (l,k) ∈ ready f) :
      ProjectedPins.Shared.compatible (GuardImplicationTable.build (base f)) l k = true :=
    Capacity.seed_compat (seed_live (seeded mem)) (seeded mem)
  have ⟨hl,hr,_⟩ := seed_model_iff.mp (seeded used)
  have inStep : e ∈ step p (ready f) := (close_fixed p seed).symm ▸ used
  have rowIn : r ∈ p.1 := row
  obtain ⟨c,inRow,supportL,supportR⟩ := (step_mem hl hr).mp inStep |>.2 r rowIn
  obtain ⟨a,model,holdsL,holdsR,holdsC⟩ := three_pin_model (base_width f) (compat (l := e.1) (k := e.2) used)
    (compat supportL) (compat supportR)
  exact ⟨a,model,(Clause.eval_eq_true_iff ..).mpr ⟨c,inRow,holdsC⟩,holdsL,holdsR⟩

theorem fixed_subset_close {p : Context} {fixed seed : Family} (stable : step p fixed = fixed)
    (scope : ∀ e ∈ fixed, e.1 ∈ p.2 ∧ e.2 ∈ p.2) (sub : fixed ⊆ seed) : fixed ⊆ close p seed := by
  have within (i : Nat) : fixed ⊆ (step p)^[i] seed := by
    induction i with
    | zero => exact sub
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro e used
      have ⟨hl,hr⟩ := scope e used
      have support := (step_mem hl hr).mp (stable.symm ▸ used)
      refine (step_mem hl hr).mpr ⟨ih used,fun r row => ?_⟩
      obtain ⟨c,seen,left,right⟩ := support.2 r row
      exact ⟨c,seen,ih left,ih right⟩
  unfold close
  rw [(run_repr p seed seed.length).1]
  exact within seed.length

theorem ready_append_iff {f : CNF Nat} {r q : Clause Nat} (row : r ∈ wideRows f)
    (short : q.length ≤ 2) (entails : Consequence f r q) (e : Support) :
    e ∈ ready (f ++ [q]) ↔ e ∈ ready f := by
  let g := f ++ [q]
  have ctx : (prepare g).2.1 = (prepare f).2.1 := by rw [prep_context,prep_context,wide_append short]
  have seedScope {h : CNF Nat} (s : Support) (used : s ∈ ready h) :
      s.1 ∈ (prepare h).2.1.2 ∧ s.2 ∈ (prepare h).2.1.2 := by
    have ⟨left,right,_⟩ := seed_model_iff.mp ((close_sublist _ _).subset used)
    exact ⟨left,right⟩
  constructor
  · intro hit
    have stable : step (prepare f).2.1 (ready g) = ready g :=
      ctx ▸ close_fixed (prepare g).2.1 (prepare g).2.2
    refine fixed_subset_close (seed := (prepare f).2.2) stable (ctx ▸ seedScope (h := g)) (fun s used => ?_) hit
    obtain ⟨left,right,a,model,yesL,yesR⟩ := seed_model_iff.mp ((close_sublist _ _).subset used)
    rw [wide_append short] at left right
    rw [base_append short,CNF.eval_append,Bool.and_eq_true] at model
    exact seed_model model.1 left right yesL yesR
  · intro hit
    have stable : step (prepare g).2.1 (ready f) = ready f :=
      ctx.symm ▸ close_fixed (prepare f).2.1 (prepare f).2.2
    refine fixed_subset_close (seed := (prepare g).2.2) stable (ctx.symm ▸ seedScope (h := f)) (fun s used => ?_) hit
    have ⟨left,right⟩ := seedScope s used
    obtain ⟨a,model,holds,yesL,yesR⟩ := closed_model used row
    have live : (base g).eval a = true := by
      rw [base_append short,CNF.eval_append,Bool.and_eq_true]
      exact ⟨model,(CNF.eval_eq_true_iff ..).mpr fun c used =>
        (List.mem_singleton.mp used).symm ▸ entails a model holds⟩
    exact seed_model live ((wide_append short).symm ▸ left) ((wide_append short).symm ▸ right) yesL yesR

private theorem contains_eq {g h : Family} (same : ∀ s : Support, s ∈ g ↔ s ∈ h) (s : Support) :
    g.contains s = h.contains s := by
  rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  exact same s

private theorem misses_eq {wide : CNF Nat} {g h : Family} (same : ∀ s : Support, s ∈ g ↔ s ∈ h) :
    misses wide g = misses wide h := by
  simp only [misses,rowFits,contains_eq same]

private theorem tryAlloc_eq {wide : CNF Nat} {g h : Family} (same : ∀ s : Support, s ∈ g ↔ s ∈ h) :
    Capacity.tryAlloc wide g = Capacity.tryAlloc wide h := by
  have choices : Capacity.liveRows wide g = Capacity.liveRows wide h := by
    simp only [Capacity.liveRows,contains_eq same]
  have compatible : Capacity.compat g = Capacity.compat h := by
    funext a b
    simp only [Capacity.compat,contains_eq same]
  simp only [Capacity.tryAlloc,Capacity.lift,Capacity.withEdges,choices,compatible]
  rfl

private theorem dead_exact (f : CNF Nat) : (prepare f).1 = true ↔ ¬ (base f).Satisfiable :=
  GuardImplicationTable.conflict_exact (base_width f)

private theorem empty_of_dead {f : CNF Nat} (dead : (prepare f).1 = true) : ready f = [] := by
  change (GuardImplicationTable.build (base f)).1 = true at dead
  simp [ready,prepare,dead,close,run]

private theorem inspect_live {f : CNF Nat} (live : (prepare f).1 = false) : Capacity.inspect f =
    if misses (wideRows f) (ready f) then some false else Capacity.tryAlloc (wideRows f) (ready f) := by
  simp only [Capacity.inspect,live,Bool.false_eq_true,ite_false]
  rfl

theorem inspect_eq_of_ready {f g : CNF Nat} (wide : wideRows g = wideRows f)
    (same : ∀ e : Support, e ∈ ready g ↔ e ∈ ready f)
    (stronger : ∀ a : Nat → Bool, (base g).eval a = true → (base f).eval a = true)
    (emptyWide : wideRows f = [] → (base f).Satisfiable → (base g).Satisfiable) :
    Capacity.inspect g = Capacity.inspect f := by
  by_cases old : (prepare f).1 = true
  · have dead : (prepare g).1 = true := (dead_exact g).mpr fun ⟨a,model⟩ =>
      (dead_exact f).mp old ⟨a,stronger a model⟩
    simp [Capacity.inspect,dead,old]
  · rw [inspect_live (Bool.eq_false_iff.mpr old)]
    by_cases dead : (prepare g).1 = true
    · have model : (base f).Satisfiable := not_not.mp fun h => old ((dead_exact f).mpr h)
      have hasRow : ∃ r ∈ wideRows f, True := by
        cases hs : wideRows f with
        | nil => exact ((dead_exact g).mp dead (emptyWide hs model)).elim
        | cons r rs => exact ⟨r,by simp,True.intro⟩
      obtain ⟨r,used,_⟩ := hasRow
      have missesOld := misses_mem.mpr ⟨r,used,r,used,fun l _ m _ hit => by
        have after := (same (l,m)).mpr hit
        rw [empty_of_dead dead] at after
        exact List.not_mem_nil after⟩
      simp [Capacity.inspect,dead,missesOld]
    · rw [inspect_live (Bool.eq_false_iff.mpr dead),wide,misses_eq same,tryAlloc_eq same]

theorem inspect_append {f : CNF Nat} {r q : Clause Nat} (row : r ∈ wideRows f)
    (short : q.length ≤ 2) (entails : Consequence f r q) : Capacity.inspect (f ++ [q]) = Capacity.inspect f := by
  apply inspect_eq_of_ready (wide_append short) (ready_append_iff row short entails)
  · intro a model
    rw [base_append short,CNF.eval_append,Bool.and_eq_true_iff] at model
    exact model.1
  · intro empty _
    rw [empty] at row
    exact (List.not_mem_nil row).elim

theorem inspect_append_all {f extra : CNF Nat} (short : ∀ q ∈ extra, q.length ≤ 2)
    (entails : ∀ q ∈ extra, ∃ r ∈ wideRows f, Consequence f r q) : Capacity.inspect (f ++ extra) = Capacity.inspect f := by
  induction extra generalizing f with
  | nil => simp
  | cons q rest ih =>
    have qshort := short q (by simp)
    obtain ⟨r,row,proof⟩ := entails q (by simp)
    rw [show f ++ q :: rest = (f ++ [q]) ++ rest by simp]
    rw [ih (fun c hc => short c (List.mem_cons_of_mem _ hc)) ?_,inspect_append row qshort proof]
    intro c hc
    obtain ⟨src,found,uses⟩ := entails c (List.mem_cons_of_mem _ hc)
    refine ⟨src,(wide_append qshort).symm ▸ found,fun a model pays => ?_⟩
    rw [base_append qshort,CNF.eval_append,Bool.and_eq_true] at model
    exact uses a model.1 pays

theorem inspect_dominated_gate {f : CNF Nat} {l r release : Lit}
    (row : [l,r,release] ∈ wideRows f)
    (dominates : ∀ a : Nat → Bool, (base f).eval a = true → a release.1 = release.2 → a l.1 = l.2) :
    Capacity.inspect (f ++ [[l,r]]) = Capacity.inspect f := by
  apply inspect_append row (by simp)
  intro a model holds
  obtain ⟨c,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp holds
  apply (Clause.eval_eq_true_iff ..).mpr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with first | second | guard
  · exact ⟨l,by simp,first ▸ yes⟩
  · exact ⟨r,by simp,second ▸ yes⟩
  · exact ⟨l,by simp,dominates a model (guard ▸ yes)⟩

end CanonicalResidual.WidePairSupport.OneRowAbsorption
