import ResidualSplitPathBranchAgreement

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open TwoTerminal (Names localRows mem_local)
open SeedBoundary (Context)
open SeedAutarky (Marks markNames Admits)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices_mem)

def Holds (scope : Names) (a : Nat → Bool) (e : Fact) : Prop :=
  if e.1 then e.2.1 ∉ scope else e.2.1 ∈ scope ∧ a e.2.1 = e.2.2

def ConsistentWith (scope : Names) (a : Nat → Bool) (s : Facts) : Prop :=
  ∀ e ∈ s, Holds scope a e

private theorem marks_admit {scope : Names} {a : Nat → Bool} {s : Facts}
    (known : ConsistentWith scope a s) : Admits (chosen s) scope.toFinset a := by
  intro l hl
  have h : l.1 ∈ scope ∧ a l.1 = l.2 := known _ (mem_chosen.mp hl)
  exact ⟨List.mem_toFinset.mpr h.1,h.2⟩

private theorem forbidden_safe {scope : Names} {a : Nat → Bool} {s : Facts}
    (known : ConsistentWith scope a s) {v : Nat} (hv : v ∈ forbidden s) : v ∉ scope := by
  obtain ⟨⟨flag,l⟩,used,rfl⟩ := List.mem_map.mp hv
  obtain ⟨inS,test⟩ := List.mem_filter.mp used
  have law := known _ inS
  change flag = true at test
  simpa [Holds,test] using law

theorem exposed_safe {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts}
    (width : BinaryBody f scope) (known : ConsistentWith scope a s) {v : Nat}
    (hv : v ∈ exposed (SeedBoundary.setup f) s) : v ∉ scope := by
  rcases List.mem_append.mp hv with earlier | derived
  · exact forbidden_safe known earlier
  · exact SeedFeedback.excluded_disjoint width (marks_admit known) v derived

theorem impossible_false {scope : Names} {a : Nat → Bool} {s : Facts}
    (known : ConsistentWith scope a s) : impossible s = false := by
  have admits := marks_admit known
  have notClash : SeedAutarky.clash (chosen s) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro bad
    obtain ⟨l,hl,opp⟩ := SeedAutarky.clash_exact.mp bad
    have yes := (admits l hl).2
    have no := (admits l.negate opp).2
    rcases l with ⟨v,b⟩
    cases b <;> simp_all [Std.Sat.Literal.negate]
  have noOverlap : (markNames (chosen s)).any (forbidden s).contains = false := by
    apply Bool.eq_false_of_not_eq_true
    intro bad
    obtain ⟨v,used,inOut⟩ := List.any_eq_true.mp bad
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    exact forbidden_safe known (List.contains_iff_mem.mp inOut) (List.mem_toFinset.mp (admits l hl).1)
  simp only [impossible,notClash,noOverlap,Bool.false_or]

theorem grow_sound {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : ConsistentWith scope a s) : ConsistentWith scope a (grow (SeedBoundary.setup f) s) := by
  intro e used
  have test := (List.mem_filter.mp used).2
  rcases Bool.or_eq_true_iff.mp test with old | fresh
  · exact known _ (List.contains_iff_mem.mp old)
  · rcases e with ⟨flag,q⟩
    cases flag
    · obtain ⟨r,hr,h⟩ := List.any_eq_true.mp fresh
      obtain ⟨_,fire,opts⟩ := SeedFeedback.forced_exact.mp h
      obtain ⟨l,hl,neg⟩ := SeedAutarky.trigger_exact.mp fire
      have admits := marks_admit known
      obtain ⟨w,hw,placed,yes⟩ := valid r hr ⟨l,hl,(admits _ neg).1⟩
      rcases opts w hw with (rfl | conflict) | absent
      · exact ⟨List.mem_toFinset.mp placed,yes⟩
      · have no := (admits _ conflict).2
        rcases w with ⟨v,b⟩
        cases b <;> simp_all [Std.Sat.Literal.negate]
      · exact (exposed_safe width known absent (List.mem_toFinset.mp placed)).elim
    · exact exposed_safe width known (List.contains_iff_mem.mp fresh)

theorem split_sound {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts} {l : Lit}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : ConsistentWith scope a s) (inside : l.1 ∈ scope) (sign : a l.1 = l.2) :
    ConsistentWith scope a (split (SeedBoundary.setup f) s l) := by
  let ctx := SeedBoundary.setup f
  have each (n : Nat) : ConsistentWith scope a ((grow ctx)^[n] (mark l :: s)) := by
    induction n with
    | zero =>
      intro e he
      rcases List.mem_cons.mp he with rfl | old
      · exact ⟨inside,sign⟩
      · exact known _ old
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact grow_sound width valid ih
  rw [split,run_eq]
  exact each _

theorem read_table {ctx : Context} {s : Facts} {l : Lit} (live : l ∈ options ctx s) :
    read (table ctx s) l = branch ctx s l := by
  unfold read table
  rw [List.find?_map]
  change ((((options ctx s).find? (· == l)).map fun q => (q,branch ctx s q)).map Prod.snd).getD none = _
  cases h : (options ctx s).find? (· == l) with
  | none =>
    have miss := List.find?_eq_none.mp h l live
    simp at miss
  | some q =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun p : Lit => p == l) h)
    subst q
    rfl

theorem share_sound {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : ConsistentWith scope a s) : ConsistentWith scope a (share (SeedBoundary.setup f) s) := by
  let ctx := SeedBoundary.setup f
  intro e used
  have test := (List.mem_filter.mp used).2
  rcases Bool.or_eq_true_iff.mp test with old | fresh
  · exact known _ (List.contains_iff_mem.mp old)
  · obtain ⟨r,hr,all⟩ := List.any_eq_true.mp fresh
    have ⟨fire,shareAll⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨l,hl,neg⟩ := SeedAutarky.trigger_exact.mp fire
    obtain ⟨q,hq,inScope,sign⟩ := valid r hr ⟨l,hl,(marks_admit known _ neg).1⟩
    have global : q ∈ ctx.1.2 := (vertices_mem f q).mpr (CNF.mem_vars.mpr ⟨r,hr,q.2,hq⟩)
    have live : q ∈ options ctx s := mem_options.mpr ⟨global,r,hr,fire,hq⟩
    have testQ := List.all_eq_true.mp shareAll q hq
    change ((read (table ctx s) q).elim true (·.contains e)) = true at testQ
    rw [read_table live] at testQ
    have branch := split_sound width valid known (List.mem_toFinset.mp inScope) sign
    have passes : impossible (split ctx s q) = false := impossible_false branch
    simp only [BranchAgreement.branch,passes,Bool.false_eq_true,ite_false,Option.elim_some] at testQ
    exact branch e (List.contains_iff_mem.mp testQ)

theorem close_sound {f : CNF Nat} {scope : Names} {a : Nat → Bool} {p : Lit}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (inside : p.1 ∈ scope) (sign : a p.1 = p.2) :
    ConsistentWith scope a (close (SeedBoundary.setup f) p) := by
  let ctx := SeedBoundary.setup f
  have each (n : Nat) : ConsistentWith scope a ((share ctx)^[n] (initial ctx p)) := by
    induction n with
    | zero =>
      intro e he
      have eq := beq_iff_eq.mp (List.mem_filter.mp he).2
      rw [eq]
      exact ⟨inside,sign⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact share_sound width valid ih
  rw [close,run_eq]
  exact each _

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement
