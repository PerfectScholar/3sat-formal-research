import ResidualTernaryPairFeedbackNative
import BinaryCoreSummary

/-! Eliminate a whole control group through its exact two-name exterior relation. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

abbrev Names := List Nat
abbrev Query := (CNF Nat × Block) × Names
abbrev Cut := Query × State

def names (b : Block) : Names := (b.1 ++ b.2).distinctVars

def bankNames (bs : List Block) : Names := bs.flatMap names

def keep (live : Names) (r : Clause Nat) : Bool := r.all fun l => live.contains l.1

def split (f : CNF Nat) (live : Names) : CNF Nat × CNF Nat :=
  (f.filter fun r => !(keep live r),f.filter (keep live))

def shared (p : CNF Nat × Block) (live : Names) : Names :=
  (p.1 ++ p.2.1 ++ p.2.2).distinctVars.filter live.contains

def layout (s : State) (b : Block) : Cut :=
  let rest := s.2.filter (· != b)
  let live := bankNames rest
  let q := split s.1 live
  (((q.1,b),shared (q.1,b) live),(q.2,rest))

def message (q : Query) : CNF Nat :=
  (BinaryCoreSummary.catalog q.2).filter (JointPhaseHull.common (phases q.1.1 q.1.2))

theorem message_spec {q : Query} {r : Clause Nat} (hr : r ∈ message q) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ q.2 :=
  (BinaryCoreSummary.catalog_spec ..).mp (List.mem_filter.mp hr).1

theorem message_rows (q : Query) (short : q.2.length ≤ 2) : (message q).length ≤ 21 := by
  have sub : (message q).Sublist (BinaryCoreSummary.catalog q.2) := List.filter_sublist
  have bound := sub.length_le
  rw [BinaryCoreSummary.catalog_length] at bound
  have square : q.2.length ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left short 2
  omega

private theorem phases_binary {f : CNF Nat} {b : Block} (wf : Binary f)
    (wl : Binary b.1) (wr : Binary b.2) : ∀ g ∈ phases f b, Binary g := by
  intro g hg r hr
  have side : g = f ++ b.1 ∨ g = f ++ b.2 := by simpa [phases] using hg
  rcases side with rfl | rfl
  · exact (List.mem_append.mp hr).elim (wf r) (wl r)
  · exact (List.mem_append.mp hr).elim (wf r) (wr r)

private theorem pinClause (ns : Names) (a t : Assignment) :
    Clause.eval t (ns.map fun v => (v,!(a v))) = true ↔ ∃ v ∈ ns, t v ≠ a v := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,sign⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact ⟨v,hv,by cases h : a v <;> simp_all⟩
  · rintro ⟨v,hv,diff⟩
    exact ⟨(v,!(a v)),List.mem_map_of_mem hv,by cases h : a v <;> cases ht : t v <;> simp_all⟩

theorem message_exact {f : CNF Nat} {b : Block} (wf : Binary f) (wl : Binary b.1) (wr : Binary b.2)
    {ns : Names} (thin : ns.length ≤ 2) (a : Assignment) :
    (message ((f,b),ns)).eval a = true ↔
      ∃ t : Assignment, f.eval t = true ∧ Model b t ∧ ∀ v ∈ ns, t v = a v := by
  classical
  have wide := phases_binary wf wl wr
  constructor
  · intro model
    by_contra missing
    let r : Clause Nat := ns.map fun v => (v,!(a v))
    have member : r ∈ BinaryCoreSummary.catalog ns := (BinaryCoreSummary.catalog_spec ..).mpr
      ⟨by simpa [r] using thin,fun _ h => by obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact hv⟩
    have implied : JointPhaseHull.common (phases f b) r = true := by
      apply (JointPhaseHull.common_spec wide r).mpr
      intro g hg t picked
      obtain ⟨base,group⟩ := (phases_exact f b t).mp ⟨g,hg,picked⟩
      apply (pinClause ns a t).mpr
      by_contra agrees
      exact missing ⟨t,base,group,fun v hv => by_contra fun ne => agrees ⟨v,hv,ne⟩⟩
    have blocked := (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨member,implied⟩)
    obtain ⟨v,_,contradiction'⟩ := (pinClause ns a a).mp blocked
    exact contradiction' rfl
  · rintro ⟨t,base,group,pins⟩
    obtain ⟨g,hg,model⟩ := (phases_exact f b t).mpr ⟨base,group⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have eq : r.eval t = r.eval a := Clause.eval_congr fun l hl => pins l.1 ((message_spec hr).2 l hl)
    exact eq ▸ (JointPhaseHull.common_spec wide r).mp (List.mem_filter.mp hr).2 g hg t model

def thin (c : Cut) : Bool := decide (c.1.2.length ≤ 2)

def splice (c : Cut) (g : CNF Nat) : State := (c.2.1 ++ g,c.2.2)

def reduce (c : Cut) : State := splice c (message c.1)

def pick (s : State) : Option Block := s.2.find? fun b => thin (layout s b)

def step (s : State) : State := (pick s).elim s fun b => reduce (layout s b)

def close (s : State) : State := step^[s.2.length] s

theorem layout_shared (s : State) (b : Block) {v : Nat} :
    v ∈ (layout s b).1.2 ↔
      (v ∈ (layout s b).1.1.1.vars ∨ v ∈ b.1.vars ∨ v ∈ b.2.vars) ∧
      v ∈ bankNames (layout s b).2.2 := by
  simp [layout,shared,CNF.mem_distinctVars,CNF.vars]

theorem split_eval (f : CNF Nat) (live : Names) (a : Assignment) :
    (f.eval a = true) ↔ (split f live).1.eval a = true ∧ (split f live).2.eval a = true := by
  simp only [split,CNF.eval_eq_true_iff,List.forall_mem_filter]
  constructor
  · intro h
    exact ⟨fun r hr _ => h r hr,fun r hr _ => h r hr⟩
  · rintro ⟨local',outside⟩ r hr
    cases h : keep live r
    · exact local' r hr (by simp [h])
    · exact outside r hr h

theorem kept_names (f : CNF Nat) (live : Names) : (split f live).2.vars ⊆ live := by
  intro v hv
  obtain ⟨r,hr,sign,h⟩ := CNF.mem_vars.mp hv
  have all := (List.mem_filter.mp hr).2
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all (v,sign) h)

theorem block_agrees {bs : List Block} {b : Block} (hb : b ∈ bs) {a t : Assignment}
    (same : ∀ v ∈ bankNames bs, t v = a v) : Model b t ↔ Model b a := by
  have contained : ∀ v, v ∈ b.1.vars ∨ v ∈ b.2.vars → v ∈ bankNames bs := by
    intro v hv
    apply List.mem_flatMap.mpr
    exact ⟨b,hb,by simpa [names,CNF.mem_distinctVars,CNF.vars] using hv⟩
  change b.1.eval t = true ∨ b.2.eval t = true ↔ b.1.eval a = true ∨ b.2.eval a = true
  rw [CNF.eval_congr (fun v hv => same v (contained v (.inl hv))),
    CNF.eval_congr (fun v hv => same v (contained v (.inr hv)))]

theorem layout_vars (s : State) (b : Block) {v : Nat}
    (hv : v ∈ (layout s b).1.2) : v ∈ bankNames s.2 :=
  (List.filter_sublist.flatMap names).subset ((layout_shared s b).mp hv).2

/-- Each accepted exterior assignment extends, and every original model projects unchanged outside. -/
theorem splice_readback {s : State} {b : Block} {g : CNF Nat} (hb : b ∈ s.2) (a : Assignment)
    (msg : g.eval a = true ↔ ∃ t : Assignment, (layout s b).1.1.1.eval t = true ∧ Model b t ∧
      ∀ v ∈ (layout s b).1.2, t v = a v) : Holds (splice (layout s b) g) a ↔
      ∃ t : Assignment, Holds s t ∧ ∀ v ∈ bankNames (splice (layout s b) g).2, t v = a v := by
  let rest := s.2.filter (· != b)
  let live := bankNames rest
  let q := split s.1 live
  let ns := shared (q.1,b) live
  change ((q.2 ++ g).eval a = true ∧ ∀ c ∈ rest, Model c a) ↔
    ∃ t : Assignment, Holds s t ∧ ∀ v ∈ live, t v = a v
  simp only [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨outside,msgModel⟩,others⟩
    obtain ⟨t,inside,group,match'⟩ := msg.mp msgModel
    let render (v : Nat) := if v ∈ live then a v else t v
    have ext (v) (hv : v ∈ live) : render v = a v := by simp [render,hv]
    have int (v) (hv : v ∈ q.1.vars ∨ v ∈ b.1.vars ∨ v ∈ b.2.vars) : render v = t v := by
      by_cases hs : v ∈ live
      · have hn : v ∈ ns := (layout_shared s b).mpr ⟨hv,hs⟩
        exact (ext v hs).trans (match' v hn).symm
      · simp [render,hs]
    have outside' : q.2.eval render = true :=
      (CNF.eval_congr fun v hv => ext v (kept_names s.1 live hv)).trans outside
    have inside' : q.1.eval render = true := (CNF.eval_congr fun v hv => int v (.inl hv)).trans inside
    have group' : Model b render := by
      change b.1.eval render = true ∨ b.2.eval render = true
      rw [CNF.eval_congr (fun v hv => int v (.inr (.inl hv))),
        CNF.eval_congr (fun v hv => int v (.inr (.inr hv)))]
      exact group
    refine ⟨render,⟨(split_eval s.1 live render).mpr ⟨inside',outside'⟩,?_⟩,ext⟩
    intro c hc
    by_cases same : c = b
    · exact same.symm ▸ group'
    · have inRest : c ∈ rest := List.mem_filter.mpr ⟨hc,by simp [same]⟩
      exact (block_agrees inRest ext).mpr (others c inRest)
  · rintro ⟨t,⟨base,all⟩,pins⟩
    obtain ⟨inside,outside⟩ := (split_eval s.1 live t).mp base
    have kept : q.2.eval a = true :=
      (CNF.eval_congr fun v hv => pins v (kept_names s.1 live hv)) ▸ outside
    have projected := msg.mpr ⟨t,inside,all b hb,fun v hv => pins v ((layout_shared s b).mp hv).2⟩
    exact ⟨⟨kept,projected⟩,fun c hc => (block_agrees hc pins).mp (all c (List.mem_filter.mp hc).1)⟩

theorem reduce_readback {s : State} {b : Block} (valid : CheckedInput s) (hb : b ∈ s.2)
    (room : thin (layout s b) = true) (a : Assignment) : Holds (reduce (layout s b)) a ↔
      ∃ t : Assignment, Holds s t ∧ ∀ v ∈ bankNames (reduce (layout s b)).2, t v = a v := by
  have innerBinary : Binary (layout s b).1.1.1 := fun r hr => valid.1 r (List.mem_filter.mp hr).1
  obtain ⟨wl,wr⟩ := valid.2 b hb
  exact splice_readback hb a (message_exact innerBinary wl wr (of_decide_eq_true room) a)

theorem reduce_exact {s : State} {b : Block} (valid : CheckedInput s) (hb : b ∈ s.2)
    (room : thin (layout s b) = true) : (∃ a, Holds (reduce (layout s b)) a) ↔ ∃ a, Holds s a := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨t,prior,_⟩ := (reduce_readback valid hb room a).mp model
    exact ⟨t,prior⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(reduce_readback valid hb room a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem splice_checked {s : State} {b : Block} {g : CNF Nat} (valid : CheckedInput s)
    (binary : Binary g) : CheckedInput (splice (layout s b) g) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with old | learned
    · exact valid.1 r (List.mem_filter.mp old).1
    · exact binary r learned
  · exact fun c hc => valid.2 c (List.mem_filter.mp hc).1

theorem reduce_checked {s : State} {b : Block} (valid : CheckedInput s) : CheckedInput (reduce (layout s b)) :=
  splice_checked valid fun _ hr => (message_spec hr).1

theorem step_cases (s : State) : step s = s ∨
    ∃ b ∈ s.2, thin (layout s b) = true ∧ step s = reduce (layout s b) := by
  cases h : pick s with
  | none => exact .inl (by simp [step,h])
  | some b =>
    have found : s.2.find? (fun d => thin (layout s d)) = some b := h
    exact .inr ⟨b,List.mem_of_find?_eq_some found,List.find?_some (p := fun d : Block => thin (layout s d)) found,
      by simp [step,h]⟩

theorem step_checked (s : State) (valid : CheckedInput s) : CheckedInput (step s) := by
  rcases step_cases s with h | ⟨b,_,_,h⟩
  · simpa [h] using valid
  · rw [h]
    exact reduce_checked valid

theorem step_exact (s : State) (valid : CheckedInput s) : (∃ a, Holds (step s) a) ↔ ∃ a, Holds s a := by
  rcases step_cases s with h | ⟨b,hb,room,h⟩
  · simp only [h]
  · rw [h]
    exact reduce_exact valid hb room

theorem rounds_exact {s : State} (valid : CheckedInput s) (n : Nat) :
    CheckedInput (step^[n] s) ∧ ((∃ a, Holds (step^[n] s) a) ↔ ∃ a, Holds s a) := by
  induction n with
  | zero => exact ⟨valid,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_checked _ ih.1,(step_exact _ ih.1).trans ih.2⟩

theorem step_bank (s : State) : (step s).2.Sublist s.2 := by
  rcases step_cases s with eq | ⟨b,_,_,eq⟩
  · rw [eq]
  · rw [eq]
    exact List.filter_sublist

def stateNames (s : State) : Names := s.1.vars ++ bankNames s.2

theorem agrees_state {s : State} {t a : Assignment}
    (pins : ∀ v ∈ stateNames s, t v = a v) (yes : Holds s t) : Holds s a :=
  ⟨(CNF.eval_congr (fun v hv => pins v (List.mem_append_left _ hv))) ▸ yes.1,
    fun c hc => (block_agrees hc (fun v hv => pins v (List.mem_append_right _ hv))).mp (yes.2 c hc)⟩

theorem splice_scope (s : State) (b : Block) {g : CNF Nat} (scope : g.vars ⊆ (layout s b).1.2) :
    stateNames (splice (layout s b) g) ⊆ bankNames (layout s b).2.2 := by
  intro v hv
  rcases List.mem_append.mp hv with inFrame | inBank
  · obtain ⟨r,hr,sign,hl⟩ := CNF.mem_vars.mp inFrame
    rcases List.mem_append.mp hr with old | new
    · exact kept_names s.1 _ (CNF.mem_vars.mpr ⟨r,old,sign,hl⟩)
    · exact (layout_shared s b).mp (scope (CNF.mem_vars.mpr ⟨r,new,sign,hl⟩)) |>.2
  · exact inBank

theorem reduce_scope (s : State) (b : Block) :
    stateNames (reduce (layout s b)) ⊆ bankNames (layout s b).2.2 := by
  apply splice_scope
  intro v h
  obtain ⟨r,hr,sign,hl⟩ := CNF.mem_vars.mp h
  exact (message_spec hr).2 (v,sign) hl

theorem step_scope (s : State) : stateNames (step s) ⊆ stateNames s := by
  rcases step_cases s with eq | ⟨b,_,_,eq⟩
  · rw [eq]
  · rw [eq]
    intro v hv
    exact List.mem_append_right _ ((List.filter_sublist.flatMap names).subset (reduce_scope s b hv))

theorem step_readback (s : State) (valid : CheckedInput s) (a : Assignment) : Holds (step s) a ↔
    ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (step s), t v = a v := by
  rcases step_cases s with eq | ⟨b,hb,room,eq⟩
  · rw [eq]
    exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨_,yes,pins⟩ => agrees_state pins yes⟩
  · simp only [eq]
    rw [reduce_readback valid hb room]
    apply exists_congr fun t => and_congr_right fun _ => ?_
    exact ⟨fun read v hv => read v (reduce_scope s b hv),fun read v hv => read v (List.mem_append_right _ hv)⟩

theorem rounds_readback {s : State} (valid : CheckedInput s) (n : Nat) (a : Assignment) :
    Holds (step^[n] s) a ↔ ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (step^[n] s), t v = a v := by
  induction n generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨_,yes,pins⟩ => agrees_state pins yes⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let q := step^[n] s
    have law := step_readback q (rounds_exact valid n).1 a
    constructor
    · intro found
      obtain ⟨w,model,pins⟩ := law.mp found
      obtain ⟨t,source,prior⟩ := (ih w).mp model
      exact ⟨t,source,fun v hv => (prior v (step_scope q hv)).trans (pins v hv)⟩
    · rintro ⟨t,source,pins⟩
      exact law.mpr ⟨t,(ih t).mpr ⟨t,source,fun _ _ => rfl⟩,pins⟩

theorem step_smaller {s : State} (h : pick s ≠ none) : (step s).2.length < s.2.length := by
  cases selected : pick s with
  | none => contradiction
  | some b =>
    have hb := List.mem_of_find?_eq_some selected
    change (s.2.find? (fun b => thin (layout s b))) = some b at selected
    rw [step,show pick s = some b from selected]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨b,hb,by simp⟩

theorem close_terminal (s : State) : pick (close s) = none := by
  have stop (n : Nat) (q : State) (fuel : q.2.length ≤ n) : pick (step^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change pick q = none
      by_contra h
      have := step_smaller h
      omega
    | succ n ih =>
      by_cases none' : pick q = none
      · rw [Function.iterate_fixed (show step q = q by simp [step,none'])]
        exact none'
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have := step_smaller none'; omega)
  exact stop _ s le_rfl

def attempt (k : Nat) (f : CNF Nat) : Option Bool := finish k (close (prepare f))

theorem attempt_exact (k : Nat) (f : CNF Nat) {b : Bool} (ok : attempt k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have invariant := rounds_exact (load_checked (attach (BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize f)))
    (prepare f).2.length
  exact (finish_exact k invariant.1 ok).trans (invariant.2.trans
    ((exists_congr (prepare_exact f)).trans (BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_exact f)))

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k f).orElse fun _ => Feedback.Pairwise.decideCNF k f

theorem decideCNF_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : decideCNF k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt k f with
  | none => exact Feedback.Pairwise.decideCNF_exact k f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    subst c
    exact attempt_exact k f h

theorem decideCNF_retains (k : Nat) (f : CNF Nat) {b : Bool}
    (found : Feedback.Pairwise.decideCNF k f = some b) : decideCNF k f = some b := by
  cases h : attempt k f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact k f h).trans
      (Feedback.Pairwise.decideCNF_exact k f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary
