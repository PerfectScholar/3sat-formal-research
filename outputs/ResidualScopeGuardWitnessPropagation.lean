import ResidualScopeGuardWitnessObligations
import ResidualHornBlock

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (Rows graph collect path path_exact)
open Obligations (Input frame)

set_option maxHeartbeats 1000000

abbrev Record := Clause Nat × Clause Nat
abbrev Board := List Record

def part (hs : List Nat) (r : Clause Nat) : Record :=
  (r.filter (fun l => !hs.contains l.1),
    (r.filter (fun l => hs.contains l.1)).map fun l => (l.1,!l.2))

def localOK (hs : List Nat) (r : Clause Nat) : Bool := decide (((part hs r).2.filter Prod.snd).length ≤ 1)

def base (p : Input) : CNF Nat := p.1.filter (localOK p.2)

def removed (p : Input) : CNF Nat := p.1.filter (fun r => !localOK p.2 r)

def guarded (o : Rows) (r : Clause Nat) : Bool := r.any fun l =>
  r.any (path o l.negate)

def safe (p : Input) : Bool :=
  let pending := removed p
  if pending.isEmpty then true else
    let o := collect (graph (frame (base p)))
    pending.all (guarded o)

def compile (p : Input) : Option Board :=
  if safe p then some ((base p).map (part p.2)) else none

def residual (cs : Board) (a : Nat → Bool) : CNF Nat :=
  (cs.filter (fun row => !row.1.eval a)).map Prod.snd

def eval (cs : Board) (a : Nat → Bool) : Bool := HornSAT.solve (residual cs a)

def assemble (hs : List Nat) (a b : Nat → Bool) (v : Nat) : Bool :=
  if hs.contains v then !b v else a v

def witness (p : Input) (cs : Board) (a : Nat → Bool) : Nat → Bool :=
  assemble p.2 a (HornSAT.assignment (residual cs a))

theorem localOK_iff {hs : List Nat} {r : Clause Nat} :
    localOK hs r = true ↔ (part hs r).2.IsHorn := by
  simp [localOK,Clause.IsHorn]

theorem part_length (hs : List Nat) (r : Clause Nat) :
    (part hs r).1.length + (part hs r).2.length = r.length := by
  simpa [part,Nat.add_comm] using (List.length_eq_length_filter_add (l := r) (fun l : Literal Nat => hs.contains l.1)).symm

theorem compile_of_local {p : Input} (all : ∀ r ∈ p.1, localOK p.2 r = true) :
    compile p = some (p.1.map (part p.2)) := by
  have no : removed p = [] := List.filter_eq_nil_iff.mpr (fun r hr => by simp [all r hr])
  have unchanged : base p = p.1 := List.filter_eq_self.mpr all
  simp [compile,safe,no,unchanged]

private theorem frame_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (frame f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun _ hr => (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mp hr).1

private theorem guarded_model {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (guard : guarded (collect (graph (frame f))) r = true) (model : f.eval a = true) : r.eval a = true := by
  obtain ⟨l,hl,has⟩ := List.any_eq_true.mp guard
  obtain ⟨q,hq,reach⟩ := List.any_eq_true.mp has
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases h : a l.1 = l.2
  · exact ⟨l,hl,h⟩
  · have start : a l.negate.1 = l.negate.2 := by
      obtain ⟨v,b⟩ := l
      cases b <;> cases e : a v <;> simp_all [Std.Sat.Literal.negate]
    exact ⟨q,hq,CNF.eval_of_reach (frame_model model) ((path_exact ..).mp reach) start⟩

theorem base_exact {p : Input} (admitted : safe p = true) (a : Nat → Bool) :
    (base p).eval a = true ↔ p.1.eval a = true := by
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    cases b : localOK p.2 r
    · have bad : r ∈ removed p := List.mem_filter.mpr ⟨used,by simp [b]⟩
      have h : (removed p).isEmpty = false := by
        cases e : removed p with
        | nil => simp [e] at bad
        | cons _ _ => rfl
      have all : (removed p).all (guarded (collect (graph (frame (base p))))) = true := by
        simpa [safe,h] using admitted
      exact guarded_model (List.all_eq_true.mp all _ bad) model
    · exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mpr ⟨used,b⟩)
  · intro model
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mp hr).1

private theorem part_outside {hs : List Nat} {r : Clause Nat} {l : Literal Nat} (h : l ∈ (part hs r).1) : l.1 ∉ hs :=
  by simpa using (List.mem_filter.mp h).2

private theorem part_inside {hs : List Nat} {r : Clause Nat} {l : Literal Nat} (h : l ∈ (part hs r).2) : l.1 ∈ hs := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact List.contains_iff_mem.mp (List.mem_filter.mp hu).2

theorem part_eval (hs : List Nat) (r : Clause Nat) (a b : Nat → Bool) :
    r.eval (assemble hs a b) = true ↔ (part hs r).1.eval a = true ∨ (part hs r).2.eval b = true := by
  have litEval (l : Literal Nat) (inside : l.1 ∈ hs) :
      (assemble hs a b) l.1 = l.2 ↔ b l.1 = !l.2 := by
    rw [assemble,ite_eq_left (List.contains_iff_mem.mpr inside)]
    cases l.2 <;> cases b l.1 <;> decide
  constructor
  · rintro ok
    obtain ⟨l,hl,accepted⟩ := (Clause.eval_eq_true_iff ..).mp ok
    by_cases inside : l.1 ∈ hs
    · have lit : (l.1,!l.2) ∈ (part hs r).2 := List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr inside⟩,rfl⟩
      exact Or.inr ((Clause.eval_eq_true_iff ..).mpr ⟨_,lit,(litEval l inside).mp accepted⟩)
    · exact Or.inl ((Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [inside]⟩,
        by simpa [assemble,inside] using accepted⟩)
  · rintro (ext | int)
    · obtain ⟨l,hl,accepted⟩ := (Clause.eval_eq_true_iff ..).mp ext
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,
        by simp [assemble,part_outside hl,accepted]⟩
    · obtain ⟨l,hl,accepted⟩ := (Clause.eval_eq_true_iff ..).mp int
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      obtain ⟨used,inside⟩ := List.mem_filter.mp hu
      exact (Clause.eval_eq_true_iff ..).mpr ⟨u,used,(litEval u (List.contains_iff_mem.mp inside)).mpr accepted⟩

theorem residual_exact (hs : List Nat) (f : CNF Nat) (a b : Nat → Bool) :
    (residual (f.map (part hs)) a).eval b = true ↔ f.eval (assemble hs a b) = true := by
  simp only [residual,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter]
  constructor
  · intro code r hr
    apply (part_eval ..).mpr
    cases h : (part hs r).1.eval a with
    | true => exact .inl rfl
    | false => exact .inr (code _ ⟨List.mem_map_of_mem hr,by simp [h]⟩)
  · intro input rec used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used.1
    exact ((part_eval ..).mp (input _ hr)).resolve_left (by simpa using used.2)

private theorem compile_parts {p : Input} {cs : Board} (hit : compile p = some cs) :
    safe p = true ∧ cs = (base p).map (part p.2) := by
  unfold compile at hit
  split at hit
  · exact ⟨by assumption,(Option.some.inj hit).symm⟩
  · simp at hit

theorem compile_eval {p : Input} {cs : Board} (hit : compile p = some cs) (a b : Nat → Bool) :
    (residual cs a).eval b = true ↔ p.1.eval (assemble p.2 a b) = true := by
  obtain ⟨ready,rfl⟩ := compile_parts hit
  exact (residual_exact ..).trans (base_exact ready _)

theorem residual_horn {p : Input} {cs : Board} (hit : compile p = some cs) (a : Nat → Bool) :
    (residual cs a).IsHorn := by
  obtain ⟨_,rfl⟩ := compile_parts hit
  intro r hr
  obtain ⟨record,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨source,listed,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  exact localOK_iff.mp (List.mem_filter.mp listed).2

theorem residual_rounds {p : Input} {cs : Board} (hit : compile p = some cs) (a : Nat → Bool) :
    (residual cs a).numVars + 1 ≤ p.2.length + 1 := by
  obtain ⟨_,rfl⟩ := compile_parts hit
  apply Nat.add_le_add_right
  refine (Finset.card_le_card (s := (residual ((base p).map (part p.2)) a).vars.toFinset) (t := p.2.toFinset) ?_).trans
    (List.toFinset_card_le _)
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  exact List.mem_toFinset.mpr (part_inside (l := (v,b)) hl)

theorem projection_exact {p : Input} {cs : Board} (hit : compile p = some cs) (a : Nat → Bool) :
    eval cs a = true ↔ ∃ b : Nat → Bool, (∀ v, v ∉ p.2 → b v = a v) ∧ p.1.eval b = true := by
  unfold eval
  rw [HornSAT.solve_eq_true_iff,and_iff_right (residual_horn hit a)]
  constructor
  · rintro ⟨b,model⟩
    exact ⟨assemble p.2 a b,fun v off => by simp [assemble,off],(compile_eval hit ..).mp model⟩
  · rintro ⟨b,agree,model⟩
    refine ⟨fun v => !b v,(compile_eval hit ..).mpr ?_⟩
    have restored : assemble p.2 a (fun v => !b v) = b := by
      funext v
      by_cases h : v ∈ p.2
      · simp [assemble,h]
      · simp [assemble,h,agree v h]
    rw [restored]
    exact model

theorem greatest_witness {p : Input} {cs : Board} (hit : compile p = some cs) {a b : Nat → Bool}
    (agree : ∀ v, v ∉ p.2 → b v = a v) (model : p.1.eval b = true) :
    p.1.eval (witness p cs a) = true ∧ (∀ v, v ∉ p.2 → witness p cs a v = a v) ∧ ∀ v, b v ≤ witness p cs a v := by
  have restored : assemble p.2 a (fun v => !b v) = b := by
    funext v
    by_cases h : v ∈ p.2
    · simp [assemble,h]
    · simp [assemble,h,agree v h]
  have bm := (compile_eval hit a (fun v => !b v)).mpr (restored.symm ▸ model)
  have horn := residual_horn hit a
  refine ⟨(compile_eval hit ..).mp (HornSAT.eval_assignment_of_satisfiable horn ⟨_,bm⟩),
    fun v off => by simp [witness,assemble,off],?_⟩
  intro v
  by_cases inside : v ∈ p.2
  · have smaller := HornSAT.assignment_le_of_eval horn bm v
    have neg : b v ≤ !HornSAT.assignment (residual cs a) v := by
      cases h : b v <;> cases s : HornSAT.assignment (residual cs a) v <;> simp_all
    simpa [witness,assemble,inside] using neg
  · simp [witness,assemble,inside,agree v inside]

def literals (cs : Board) : Nat := (cs.map fun r => r.1.length + r.2.length).sum

theorem compile_size {p : Input} {cs : Board} (hit : compile p = some cs) :
    cs.length ≤ p.1.length ∧ literals cs ≤ (p.1.map List.length).sum := by
  obtain ⟨_,rfl⟩ := compile_parts hit
  refine ⟨by simp [base,List.length_filter_le],?_⟩
  have replaced : (fun r : Record => r.1.length + r.2.length) ∘ part p.2 = List.length :=
    funext (part_length p.2)
  rw [literals,List.map_map,replaced]
  have size (g : CNF Nat) : ((g.filter (localOK p.2)).map List.length).sum ≤ (g.map List.length).sum := by
    induction g with
    | nil => simp
    | cons r rest ih =>
      cases b : localOK p.2 r <;> simp [b] <;> omega
  exact size p.1

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation
