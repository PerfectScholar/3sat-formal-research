import ResidualScopeGuardWitnessPropagationNative
import ResidualPureSweep

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1200000

def exterior (b : Board) : CNF Nat := b.map Prod.fst

def clean (b : Board) : Board := b.filter (fun r => PureSweep.keep (exterior b) r.1)

def Feasible (b : Board) : Prop := ∃ a : Nat → Bool, eval b a = true

def Good (b : Board) : Prop := ∀ r ∈ b, r.2.IsHorn

theorem compile_good {p : Obligations.Input} {b : Board} (made : compile p = some b) : Good b := by
  have internal : ∀ c ∈ b, c.2.IsHorn := by
    unfold compile at made
    split at made
    · cases made
      intro c hc
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
      exact localOK_iff.mp (List.mem_filter.mp hr).2
    · simp at made
  exact internal

theorem clean_good {b : Board} (h : Good b) : Good (clean b) := fun _ hr => h _ (List.mem_filter.mp hr).1

theorem board_eval (b : Board) (a u : Nat → Bool) : (residual b a).eval u = true ↔
    ∀ r ∈ b, r.1.eval a = true ∨ r.2.eval u = true := by
  simp only [residual,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter]
  constructor
  · intro yes r hr
    cases h : r.1.eval a
    · exact Or.inr (yes r ⟨hr,by simp [h]⟩)
    · exact Or.inl rfl
  · intro yes r hr
    exact (yes r hr.1).resolve_left (by simpa using hr.2)

private theorem residual_good {b : Board} (h : Good b) (a : Nat → Bool) : (residual b a).IsHorn := by
  intro r hr
  obtain ⟨x,seen,rfl⟩ := List.mem_map.mp hr
  exact h _ (List.mem_filter.mp seen).1

theorem feasible_iff {b : Board} (h : Good b) : Feasible b ↔
    ∃ a u : Nat → Bool, ∀ r ∈ b, r.1.eval a = true ∨ r.2.eval u = true := by
  simp only [Feasible,eval,HornSAT.solve_eq_true_iff,and_iff_right (residual_good h _),CNF.Satisfiable,board_eval]

private theorem repair_on {b : Board} {r : Propagation.Record} (hr : r ∈ b)
    {l : Literal Nat} (hl : l ∈ r.1) : PureSweep.occurs (exterior b) l = true :=
  (PureSweep.occurs_iff ..).mpr ⟨r.1,List.mem_map_of_mem hr,hl⟩

private theorem clean_repair {b : Board} {a u : Nat → Bool}
    (yes : ∀ r ∈ clean b, r.1.eval a = true ∨ r.2.eval u = true) :
    ∀ r ∈ b, r.1.eval (PureSweep.repair (exterior b) a) = true ∨ r.2.eval u = true := by
  intro r hr
  cases kept : PureSweep.keep (exterior b) r.1
  · have missing : ∃ l ∈ r.1, PureSweep.occurs (exterior b) (l.1,!l.2) = false := by
      by_contra! none
      have all : PureSweep.keep (exterior b) r.1 = true := List.all_eq_true.mpr fun l hl => by
        cases h : PureSweep.occurs (exterior b) (l.1,!l.2)
        · exact (none l hl h).elim
        · rfl
      simp [kept] at all
    obtain ⟨⟨v,s⟩,hl,off⟩ := missing
    have here := repair_on hr hl
    refine Or.inl ((Clause.eval_eq_true_iff ..).mpr ⟨(v,s),hl,?_⟩)
    cases s <;> simp_all [PureSweep.repair]
  · have live : r ∈ clean b := List.mem_filter.mpr ⟨hr,kept⟩
    rcases yes r live with outside | inside
    · obtain ⟨⟨v,s⟩,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp outside
      have here := repair_on hr hl
      have across := List.all_eq_true.mp kept (v,s) hl
      refine Or.inl ((Clause.eval_eq_true_iff ..).mpr ⟨(v,s),hl,?_⟩)
      cases s <;> simp_all [PureSweep.repair]
    · exact Or.inr inside

theorem clean_exact {b : Board} (h : Good b) : Feasible (clean b) ↔ Feasible b := by
  rw [feasible_iff (clean_good h),feasible_iff h]
  constructor
  · rintro ⟨a,u,yes⟩
    exact ⟨PureSweep.repair (exterior b) a,u,clean_repair yes⟩
  · rintro ⟨a,u,yes⟩
    exact ⟨a,u,fun r hr => yes r (List.mem_filter.mp hr).1⟩

def head (r : Propagation.Record) : Bool := r.2.any Prod.snd

def heads (b : Board) : CNF Nat := ((b.filter head).map Prod.snd).dedup

def tests (b : Board) (r : Clause Nat) : CNF Nat := (b.filter (fun x => x.2 == r)).map Prod.fst

def short (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def force (b : Board) (r : Clause Nat) : Bool :=
  let alternatives := tests b r
  short alternatives && !TwoSAT.solve alternatives

def lowerRules (b : Board) : CNF Nat := (heads b).filter (force b)

def liveRules (b : Board) (a : Nat → Bool) : CNF Nat :=
  ((b.filter (fun r => head r && !r.1.eval a)).map Prod.snd)

def demandsAt (b : Board) (mark : List Nat) : CNF Nat :=
  (b.filter (fun r => !head r && !r.2.eval mark.contains)).map Prod.fst

def demands (b : Board) (rules : CNF Nat) : CNF Nat :=
  demandsAt b (HornSAT.forced rules (rules.numVars+1))

def bounds (b : Board) : CNF Nat × CNF Nat :=
  let all := heads b
  (demands b (all.filter (force b)),demands b all)

theorem short_iff {f : CNF Nat} : short f = true ↔ ∀ r ∈ f, r.length ≤ 2 := by simp [short]

theorem force_exact {b : Board} {r : Clause Nat} (width : short (tests b r) = true) :
    force b r = true ↔ ¬ (tests b r).Satisfiable := by
  change (short (tests b r) && !TwoSAT.solve (tests b r)) = true ↔ _
  rw [width,Bool.true_and]
  have correct : TwoSAT.solve (tests b r) = true ↔ (tests b r).Satisfiable :=
    (TwoSAT.solve_eq_true_iff _).trans (and_iff_right (short_iff.mp width))
  cases e : TwoSAT.solve (tests b r)
  · have impossible : ¬ (tests b r).Satisfiable := fun h => Bool.false_ne_true (e.symm.trans (correct.mpr h))
    simp [impossible]
  · simp [correct.mp e]

private theorem heads_iff {b : Board} {r : Clause Nat} : r ∈ heads b ↔ ∃ x ∈ b, head x = true ∧ x.2 = r := by
  simp [heads,List.mem_map,List.mem_filter,and_assoc]

private theorem live_iff {b : Board} {a : Nat → Bool} {r : Clause Nat} : r ∈ liveRules b a ↔
    ∃ x ∈ b, head x = true ∧ x.1.eval a = false ∧ x.2 = r := by
  simp [liveRules,List.mem_map,List.mem_filter,Bool.and_eq_true,and_assoc]

theorem compiled_tests_short {p : Obligations.Input} {b : Board} {r : Clause Nat}
    (built : compile p = some b) (width : ∀ c ∈ p.1, c.length ≤ 3) (inside : r ∈ heads b) :
    short (tests b r) = true := by
  obtain ⟨known,_,headed,eq⟩ := heads_iff.mp inside
  apply short_iff.mpr
  intro c hc
  obtain ⟨entry,seen,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hr,matchRow⟩ := List.mem_filter.mp seen
  have positive : head entry = true := by simpa [head,beq_iff_eq.mp matchRow,← eq] using headed
  have stored : b = (base p).map (part p.2) := by
    unfold compile at built
    split at built
    · exact (Option.some.inj built).symm
    · simp at built
  rw [stored] at hr
  obtain ⟨orig,hOrig,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,_⟩ := List.any_eq_true.mp positive
  have nonempty := List.length_pos_iff.mpr (List.ne_nil_of_mem hl)
  have length := part_length p.2 orig
  have bound := width orig (List.mem_filter.mp hOrig).1
  omega

theorem force_activation {b : Board} {r : Clause Nat} (width : short (tests b r) = true) :
    force b r = true ↔ ∀ a : Nat → Bool, ∃ x ∈ b, x.2 = r ∧ x.1.eval a = false := by
  rw [force_exact width]
  constructor
  · intro no a
    by_contra! none
    apply no
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp hc
    exact Bool.eq_true_of_not_eq_false (none x (List.mem_filter.mp seen).1 (beq_iff_eq.mp (List.mem_filter.mp seen).2))
  · rintro no ⟨a,model⟩
    obtain ⟨x,hx,eq,off⟩ := no a
    have used : x.1 ∈ tests b r := List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr eq⟩)
    have impossible := (CNF.eval_eq_true_iff ..).mp model _ used
    simp [off] at impossible

theorem lower_subset (b : Board) (a : Nat → Bool) : lowerRules b ⊆ liveRules b a := by
  intro r h
  obtain ⟨headRow,forced⟩ := List.mem_filter.mp h
  have width : short (tests b r) = true := (Bool.and_eq_true_iff.mp forced).1
  obtain ⟨x,_,headed,same⟩ := heads_iff.mp headRow
  obtain ⟨entry,inB,inner,off⟩ := (force_activation width).mp forced a
  exact live_iff.mpr ⟨entry,inB,by simpa [head,inner,← same] using headed,off,inner⟩

theorem live_subset (b : Board) (a : Nat → Bool) : liveRules b a ⊆ heads b := by
  intro r seen
  obtain ⟨x,hx,yes,_,eq⟩ := live_iff.mp seen
  exact heads_iff.mpr ⟨x,hx,yes,eq⟩

private theorem head_model {b : Board} {f : CNF Nat} (sub : f ⊆ heads b) : f.eval (fun _ => true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨x,_,yes,rfl⟩ := heads_iff.mp (sub hc)
  obtain ⟨l,hl,sign⟩ := List.any_eq_true.mp yes
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,sign.symm⟩

private theorem head_horn {b : Board} {f : CNF Nat} (good : Good b) (sub : f ⊆ heads b) : f.IsHorn := by
  intro c hc
  obtain ⟨x,hx,_,rfl⟩ := heads_iff.mp (sub hc)
  exact good x hx

private theorem head_assignment {b : Board} {f : CNF Nat} (good : Good b) (sub : f ⊆ heads b) :
    f.eval (HornSAT.assignment f) = true :=
  HornSAT.eval_assignment_of_satisfiable (head_horn good sub) ⟨_,head_model sub⟩

theorem assignment_mono {b : Board} {f g : CNF Nat} (good : Good b) (upper : g ⊆ heads b) (sub : f ⊆ g) (v : Nat) :
    HornSAT.assignment f v ≤ HornSAT.assignment g v :=
  HornSAT.assignment_le_of_eval (head_horn good (fun _ hr => upper (sub hr)))
    ((CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp (head_assignment good upper) c (sub hc)) v

private theorem denial_down {r : Propagation.Record} {a u : Nat → Bool} (none : head r = false)
    (below : ∀ v, a v ≤ u v) (yes : r.2.eval u = true) : r.2.eval a = true := by
  obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have neg : l.2 = false := by
    cases sb : l.2
    · rfl
    · have positive : head r = true := List.any_eq_true.mpr ⟨l,hl,sb⟩
      simp [none] at positive
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
  have bound := below l.1
  rw [bit,neg] at bound
  rw [neg]
  cases h : a l.1
  · rfl
  · rw [h] at bound
    exact (show ¬ true ≤ false by decide) bound |>.elim

private theorem demands_mem {b : Board} {f : CNF Nat} {c : Clause Nat} : c ∈ demands b f ↔
    ∃ r ∈ b, head r = false ∧ r.2.eval (HornSAT.assignment f) = false ∧ r.1 = c := by
  have same : HornSAT.assignment f = (HornSAT.forced f (f.numVars+1)).contains := rfl
  simp [demands,demandsAt,same,List.mem_map,List.mem_filter,Bool.and_eq_true,and_assoc]

theorem demands_exact (b : Board) (f : CNF Nat) (a : Nat → Bool) : (demands b f).eval a = true ↔
    ∀ r ∈ b, head r = false → r.2.eval (HornSAT.assignment f) = false → r.1.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro yes r hr nh off
    exact yes _ (demands_mem.mpr ⟨r,hr,nh,off,rfl⟩)
  · intro yes c hc
    obtain ⟨r,hr,nh,off,rfl⟩ := demands_mem.mp hc
    exact yes r hr nh off

theorem live_exact {b : Board} (good : Good b) (a : Nat → Bool) :
    eval b a = true ↔ (demands b (liveRules b a)).eval a = true := by
  rw [eval,HornSAT.solve_eq_true_iff,and_iff_right (residual_good good a),demands_exact]
  constructor
  · rintro ⟨u,model⟩ r hr none miss
    have h := (board_eval ..).mp model
    have considered : (liveRules b a).eval u = true := (CNF.eval_eq_true_iff ..).mpr (by
      intro c hc
      obtain ⟨entry,here,_,outside,rfl⟩ := live_iff.mp hc
      exact (h entry here).resolve_left (by simp [outside]))
    have below := HornSAT.assignment_le_of_eval (head_horn good (live_subset b a)) considered
    apply (h r hr).resolve_right
    intro holds
    have must := denial_down none below holds
    simp [miss] at must
  · intro yes
    have witness := head_assignment good (live_subset b a)
    refine ⟨HornSAT.assignment (liveRules b a),(board_eval ..).mpr ?_⟩
    intro r hr
    cases out : r.1.eval a
    · right
      cases h : head r
      · cases t : r.2.eval (HornSAT.assignment (liveRules b a))
        · have yes' := yes r hr h t
          simp [out] at yes'
        · rfl
      · exact (CNF.eval_eq_true_iff ..).mp witness _ (live_iff.mpr ⟨r,hr,h,out,rfl⟩)
    · exact Or.inl rfl

private theorem demands_mono {b : Board} {f g : CNF Nat} (low : ∀ v, HornSAT.assignment f v ≤ HornSAT.assignment g v) :
    demands b f ⊆ demands b g := by
  intro r listed
  obtain ⟨rec,hr,neg,off,rfl⟩ := demands_mem.mp listed
  have no : rec.2.eval (HornSAT.assignment g) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have trueAt := denial_down neg low yes
    simp [trueAt] at off
  exact demands_mem.mpr ⟨rec,hr,neg,no,rfl⟩

theorem sandwich {b : Board} (good : Good b) (a : Nat → Bool) :
    ((bounds b).2.eval a = true → eval b a = true) ∧
    (eval b a = true → (bounds b).1.eval a = true) := by
  have left := assignment_mono good (live_subset b a) (lower_subset b a)
  have right := assignment_mono good (fun _ h => h) (live_subset b a)
  rw [live_exact good]
  exact ⟨fun h => (CNF.eval_eq_true_iff ..).mpr fun _ hc => (CNF.eval_eq_true_iff ..).mp h _ (demands_mono right hc),
    fun h => (CNF.eval_eq_true_iff ..).mpr fun _ hc => (CNF.eval_eq_true_iff ..).mp h _ (demands_mono left hc)⟩

theorem coincident_exact {b : Board} (good : Good b) (same : (bounds b).1 = (bounds b).2) (a : Nat → Bool) :
    (bounds b).1.eval a = true ↔ eval b a = true :=
  ⟨fun h => (sandwich good a).1 (same ▸ h),(sandwich good a).2⟩

def decideBounds (p : CNF Nat × CNF Nat) : Option Bool :=
  if p.1 == p.2 then
    if short p.1 then some (TwoSAT.solve p.1) else none
  else if short p.1 && !TwoSAT.solve p.1 then some false
  else if short p.2 && TwoSAT.solve p.2 then some true
  else none

theorem decideBounds_exact {b : Board} {answer : Bool} (good : Good b) (h : decideBounds (bounds b) = some answer) :
    answer = true ↔ Feasible b := by
  unfold decideBounds at h
  split at h
  · rename_i eq
    split at h
    · rename_i width
      cases h
      rw [TwoSAT.solve_eq_true_iff,and_iff_right (short_iff.mp width)]
      exact exists_congr fun a => coincident_exact good (beq_iff_eq.mp eq) a
    · simp at h
  · split at h
    · rename_i rejected
      cases h
      have flags := Bool.and_eq_true_iff.mp rejected
      have no : ¬ (bounds b).1.Satisfiable := by
        intro sat
        have impossible := (TwoSAT.solve_eq_true_iff _).mpr ⟨short_iff.mp flags.1,sat⟩
        simp [impossible] at flags
      exact ⟨by simp,fun ⟨a,model⟩ => (no ⟨a,(sandwich good a).2 model⟩).elim⟩
    · split at h
      · rename_i accepted
        cases h
        obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp (Bool.and_eq_true_iff.mp accepted).2).2
        exact ⟨fun _ => ⟨a,(sandwich good a).1 model⟩,fun _ => rfl⟩
      · simp at h

def decideBoard (b : Board) : Option Bool := decideBounds (bounds (clean b))

theorem decideBoard_exact {b : Board} {answer : Bool} (good : Good b) (h : decideBoard b = some answer) :
    answer = true ↔ Feasible b := (decideBounds_exact (clean_good good) h).trans (clean_exact good)

def run (p : Obligations.Input) : Option Bool := (compile p).bind decideBoard

theorem run_exact {p : Obligations.Input} {answer : Bool} (h : run p = some answer) : answer = true ↔ p.1.Satisfiable := by
  cases built : compile p with
  | none => simp [run,built] at h
  | some b =>
    refine (decideBoard_exact (compile_good built) (by simpa [run,built] using h)).trans ?_
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨u,_,model⟩ := (projection_exact built a).mp h
      exact ⟨u,model⟩
    · rintro ⟨a,h⟩
      exact ⟨a,(projection_exact built a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope
