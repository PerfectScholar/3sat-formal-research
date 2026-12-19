import ResidualScopeGuardMatchingTwoChains

/-! Build one implication graph and reuse its reachable sets for every semantic comparison. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorChain (Lit)
open Std.Sat (Literal)

abbrev Path (f : CNF Nat) := Relation.ReflTransGen f.Implies
abbrev Rows := List (Lit × Clause Nat)
abbrev Graph := Clause Nat × Rows
abbrev Oracle := Bool × Rows

def vertices (f : CNF Nat) : Clause Nat := f.distinctVars.flatMap fun v => [(v,false),(v,true)]

def recordRows (ls : Clause Nat) (body : Lit → Clause Nat) : Rows := ls.map fun l => (l,body l)

def read (t : Rows) (l : Lit) : Clause Nat := ((t.find? fun r => r.1 == l).map Prod.snd).getD []

def graph (f : CNF Nat) : Graph :=
  let ls := vertices f
  (ls,recordRows ls fun l => ls.filter (TwoSAT.hasImpEdge f l))

def grow (g : Graph) (seen : Clause Nat) : Clause Nat :=
  g.1.filter fun v => seen.contains v || seen.any (fun u => (read g.2 u).contains v)

def reachable (g : Graph) (l : Lit) : Clause Nat := (grow g)^[g.1.length+1] (g.1.filter (· == l))

def collect (g : Graph) : Rows := recordRows g.1 (reachable g)

def path (t : Rows) (l r : Lit) : Bool := (l == r) || (read t l).contains r

def conflict (f : CNF Nat) (t : Rows) : Bool := f.contains [] || f.distinctVars.any fun v =>
  path t (v,true) (v,false) && path t (v,false) (v,true)

def build (f : CNF Nat) : Oracle :=
  let t := collect (graph f)
  (conflict f t,t)

def precedes (o : Oracle) (l r : Lit) : Bool :=
  o.1 || path o.2 l l.negate || path o.2 r.negate r || path o.2 l r

theorem vertices_mem (f : CNF Nat) (l : Lit) : l ∈ vertices f ↔ l.1 ∈ f.vars := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [vertices,List.mem_flatMap,CNF.mem_distinctVars]

theorem vertices_size (f : CNF Nat) : (vertices f).length = f.numVars + f.numVars := by
  simp [vertices,List.length_flatMap,CNF.length_distinctVars,Nat.mul_two]

theorem read_records (ls : Clause Nat) (body : Lit → Clause Nat) (l : Lit) :
    read (recordRows ls body) l = if l ∈ ls then body l else [] := by
  induction ls with
  | nil => simp [read,recordRows]
  | cons u us ih =>
    by_cases same : u = l
    · subst u
      simp [read,recordRows]
    · have absent : l ≠ u := Ne.symm same
      simpa [read,recordRows,List.find?_cons,same,absent] using ih

private theorem arc_names {f : CNF Nat} {l r : Lit} (h : f.Implies l r) : l.1 ∈ f.vars ∧ r.1 ∈ f.vars := by
  obtain ⟨c,hc,hfirst,hsecond,_⟩ := h
  exact ⟨CNF.mem_vars.mpr ⟨c,hc,l.negate.2,hfirst⟩,CNF.mem_vars.mpr ⟨c,hc,r.2,hsecond⟩⟩

theorem graph_arc (f : CNF Nat) (l r : Lit) : r ∈ read (graph f).2 l ↔ f.Implies l r := by
  change r ∈ read (recordRows (vertices f) fun u => (vertices f).filter (TwoSAT.hasImpEdge f u)) l ↔ _
  rw [read_records]
  split
  · rw [List.mem_filter,TwoSAT.hasImpEdge_eq_true_iff,vertices_mem]
    exact ⟨And.right,fun edge => ⟨(arc_names edge).2,edge⟩⟩
  · rename_i absent
    exact ⟨fun h => (List.not_mem_nil h).elim,fun edge => (absent ((vertices_mem f l).mpr (arc_names edge).1)).elim⟩

theorem grow_sublist (g : Graph) (s : Clause Nat) : (grow g s).Sublist g.1 := List.filter_sublist

private theorem grow_mem (f : CNF Nat) (s : Clause Nat) (l : Lit) :
    l ∈ grow (graph f) s ↔ l.1 ∈ f.vars ∧ (l ∈ s ∨ ∃ m ∈ s, f.Implies m l) := by
  simp only [grow,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,graph_arc]
  rw [show (graph f).1 = vertices f from rfl,vertices_mem]

private theorem reachFrom_agrees (f : CNF Nat) (l : Lit) (n : Nat) (r : Lit) :
    r ∈ (grow (graph f))^[n] ((vertices f).filter (· == l)) ↔ r ∈ TwoSAT.reachFrom f l n := by
  induction n generalizing r with
  | zero => simp [TwoSAT.reachFrom,vertices_mem,TwoSAT.mem_lits_iff]
  | succ n ih =>
    simp only [Function.iterate_succ_apply',grow_mem]
    rw [TwoSAT.reachFrom,Function.iterate_succ_apply',TwoSAT.mem_stepReach]
    simp only [ih,TwoSAT.reachFrom]

theorem reachable_agrees (f : CNF Nat) (l r : Lit) :
    r ∈ reachable (graph f) l ↔ r ∈ TwoSAT.reach f l := by
  unfold reachable TwoSAT.reach
  change r ∈ (grow (graph f))^[(vertices f).length+1] ((vertices f).filter (· == l)) ↔ _
  rw [vertices_size]
  exact reachFrom_agrees f l _ r

theorem path_exact (f : CNF Nat) (l r : Lit) : path (collect (graph f)) l r = true ↔ Path f l r := by
  unfold path collect
  rw [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,read_records]
  change (l = r ∨ r ∈ if l ∈ vertices f then reachable (graph f) l else []) ↔ _
  by_cases live : l ∈ vertices f
  · rw [ite_eq_left live,reachable_agrees,TwoSAT.mem_reach_iff ((vertices_mem f l).mp live)]
    exact ⟨fun h => h.elim (fun eq => eq ▸ Relation.ReflTransGen.refl) id,Or.inr⟩
  · rw [ite_eq_right live]
    constructor
    · rintro (rfl | empty)
      · exact .refl
      · exact (List.not_mem_nil empty).elim
    · intro route
      rcases route.cases_head with same | ⟨m,edge,_⟩
      · exact Or.inl same
      · exact (live ((vertices_mem f l).mpr (arc_names edge).1)).elim

theorem conflict_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) :
    conflict f (collect (graph f)) = true ↔ ¬ f.Satisfiable := by
  rw [CNF.not_satisfiable_iff_of_width_le_two width]
  simp only [conflict,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,path_exact]
  apply or_congr_right
  constructor
  · exact fun ⟨v,_,a,b⟩ => ⟨v,a,b⟩
  · rintro ⟨v,a,b⟩
    refine ⟨v,CNF.mem_distinctVars.mpr ?_,a,b⟩
    rcases a.cases_head with impossible | ⟨m,edge,_⟩
    · cases impossible
    · exact (arc_names edge).1

private theorem literal_not_negated (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem complementary {f : CNF Nat} {l r x : Lit}
    (fromLeft : Path f l x) (fromRight : Path f r x.negate) : Path f l r.negate := by
  have back := CNF.reach_negate fromRight
  rw [literal_not_negated] at back
  exact fromLeft.trans back

private theorem jointly_realized {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {l r : Lit} (sat : f.Satisfiable) (safeL : ¬ Path f l l.negate) (safeR : ¬ Path f r r.negate)
    (safePair : ¬ Path f l r.negate) : ∃ a, f.eval a = true ∧ a l.1 = l.2 ∧ a r.1 = r.2 := by
  classical
  obtain ⟨base,model⟩ := sat
  let keep (x : Lit) := Path f l x ∨ Path f r x
  have closed {x y : Lit} (hx : keep x) (arc : f.Implies x y) : keep y :=
    hx.imp (fun p => p.tail arc) (fun p => p.tail arc)
  have consistent {x : Lit} (hx : keep x) (nx : keep x.negate) : False := by
    rcases hx with h | h <;> rcases nx with k | k
    · exact safeL (complementary h k)
    · exact safePair (complementary h k)
    · apply safePair
      have back := complementary h k
      have h' := CNF.reach_negate back
      rw [literal_not_negated] at h'
      exact h'
    · exact safeR (complementary h k)
  let a (v : Nat) := if keep (v,true) then true else if keep (v,false) then false else base v
  have setKept (x : Lit) (hx : keep x) : a x.1 = x.2 := by
    rcases x with ⟨v,b⟩
    cases b
    · have notOther : ¬ keep (v,true) := fun h => consistent hx h
      simp [a,hx,notOther]
    · simp [a,hx]
  have unchanged (x : Lit) (no : ¬ keep x.negate) (orig : base x.1 = x.2) : a x.1 = x.2 := by
    by_cases h : keep x
    · exact setKept x h
    · rcases x with ⟨v,b⟩
      cases b <;> simp_all [a,Std.Sat.Literal.negate]
  have holds : f.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨m,hm,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases hit : keep m.negate
    · have small := width c hc
      have partner : ∃ u ∈ c, ∀ x ∈ c, x = m ∨ x = u := by
        rcases c with _ | ⟨u, _ | ⟨v, _ | ⟨w,rest⟩⟩⟩
        · simp at hm
        · obtain rfl := List.mem_singleton.mp hm
          exact ⟨m,by simp,by simp⟩
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl | rfl
          · exact ⟨v,by simp,by simp⟩
          · exact ⟨u,by simp,by simp [or_comm]⟩
        · simp at small
      obtain ⟨u,hu,all⟩ := partner
      have arc : f.Implies m.negate u := ⟨c,hc,by rwa [literal_not_negated],hu,by simpa only [literal_not_negated] using all⟩
      exact ⟨u,hu,setKept u (closed hit arc)⟩
    · exact ⟨m,hm,unchanged m hit yes⟩
  exact ⟨a,holds,setKept l (.inl .refl),setKept r (.inr .refl)⟩

theorem precedes_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (l r : Lit) :
    precedes (build f) l r = true ↔ GuardAnchorOrder.Precedes f l r := by
  simp only [precedes,build,Bool.or_eq_true,path_exact,conflict_exact width,GuardAnchorOrder.Precedes]
  constructor
  · rintro (((dead | badL) | forcedR) | direct) a model yes
    · exact (dead ⟨a,model⟩).elim
    · exact ((holds_negate a l).mp (CNF.eval_of_reach model badL (beq_iff_eq.mp yes)) (beq_iff_eq.mp yes)).elim
    · apply beq_iff_eq.mpr
      by_contra missing
      exact missing (CNF.eval_of_reach model forcedR ((holds_negate a r).mpr missing))
    · exact beq_iff_eq.mpr (CNF.eval_of_reach model direct (beq_iff_eq.mp yes))
  · intro implied
    by_contra no
    push Not at no
    have live : f.Satisfiable := by tauto
    have safeR : ¬ Path f r.negate r.negate.negate := by simpa only [literal_not_negated] using no.1.2
    have safePair : ¬ Path f l r.negate.negate := by simpa only [literal_not_negated] using no.2
    obtain ⟨a,model,left,right⟩ := jointly_realized width live no.1.1.2 safeR safePair
    exact (holds_negate a r).mp right (beq_iff_eq.mp (implied a model (beq_iff_eq.mpr left)))

theorem precedes_eq {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) :
    precedes (build f) = GuardAnchorOrder.precedes f := by
  funext l r
  exact Bool.eq_iff_iff.mpr ((precedes_exact width l r).trans (GuardAnchorOrder.precedes_exact width l r).symm)

end CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
