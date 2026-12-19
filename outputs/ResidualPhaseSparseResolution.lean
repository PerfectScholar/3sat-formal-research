import ResidualPhaseNeighbourhoodProjection
import ResidualSinglePairPivot

/-! Resolve a private pivot in each affected left branch, retaining the original groups. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

open Cslib.Logic.PL

abbrev Query := Split × Nat

def header (p : Query) : Rectangle.Pair := Rectangle.slice [p.2] p.1.1.1

def branch (p : Query) (f : CNF Nat) : BoundedPivot.Input := ((header p).1 ++ f,p.2)

def rightPhases (s : Split) : List (CNF Nat) := s.2.flatMap Prod.snd
def leftPhases (s : Split) : List (CNF Nat) := s.2.flatMap Prod.fst

def rightRows (s : Split) : CNF Nat := s.1.2 ++ (rightPhases s).flatten
def leftRows (s : Split) : CNF Nat := s.1.1 ++ (leftPhases s).flatten
def leftNames (s : Split) : List Nat := (leftRows s).distinctVars

private theorem append_vars {f g : CNF Nat} {v : Nat} :
    v ∈ (f ++ g).vars ↔ v ∈ f.vars ∨ v ∈ g.vars := by
  simp only [CNF.mem_vars,List.mem_append]
  constructor
  · rintro ⟨r,h | h,b,hb⟩
    · exact .inl ⟨r,h,b,hb⟩
    · exact .inr ⟨r,h,b,hb⟩
  · rintro (⟨r,h,b,hb⟩ | ⟨r,h,b,hb⟩)
    · exact ⟨r,.inl h,b,hb⟩
    · exact ⟨r,.inr h,b,hb⟩

private theorem flatten_vars {ps : List (CNF Nat)} {v : Nat} :
    v ∈ CNF.vars ps.flatten ↔ ∃ f ∈ ps, v ∈ f.vars := by
  simp only [CNF.mem_vars,List.mem_flatten]
  exact ⟨fun ⟨r,⟨f,hf,hr⟩,b,hb⟩ => ⟨f,hf,r,hr,b,hb⟩,
    fun ⟨f,hf,r,hr,b,hb⟩ => ⟨r,⟨f,hf,hr⟩,b,hb⟩⟩

theorem mem_leftNames {s : Split} {v : Nat} : v ∈ leftNames s ↔
    v ∈ s.1.1.vars ∨ ∃ g ∈ s.2, ∃ f ∈ g.1, v ∈ f.vars := by
  simp only [leftNames,CNF.mem_distinctVars,leftRows,append_vars,flatten_vars,leftPhases,List.mem_flatMap]
  exact or_congr Iff.rfl ⟨fun ⟨f,⟨g,hg,hf⟩,hv⟩ => ⟨g,hg,f,hf,hv⟩,
    fun ⟨g,hg,f,hf,hv⟩ => ⟨f,⟨g,hg,hf⟩,hv⟩⟩

theorem rightFree_iff {s : Split} {v : Nat} : RightFree s v ↔ v ∉ (rightRows s).vars := by
  simp only [RightFree,rightRows,append_vars,flatten_vars,rightPhases,List.mem_flatMap,not_or]
  exact and_congr_right (fun _ => ⟨fun free ⟨f,⟨g,hg,hf⟩,hv⟩ => free g hg f hf hv,
    fun free g hg f hf hv => free ⟨f,⟨g,hg,hf⟩,hv⟩⟩)

def admissible (p : Query) : Bool := (!(rightRows p.1).vars.contains p.2) &&
  p.1.2.all fun g => g.1.all fun f => SinglePairPivot.eligible (branch p f)

theorem admissible_iff {p : Query} : admissible p = true ↔
    RightFree p.1 p.2 ∧ ∀ g ∈ p.1.2, ∀ f ∈ g.1, SinglePairPivot.eligible (branch p f) = true := by
  simp only [admissible,Bool.and_eq_true,List.all_eq_true,rightFree_iff,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

def resolve (p : Query) : Split :=
  (((header p).2,p.1.1.2),p.1.2.map fun g => (g.1.map (BoundedPivot.output ∘ branch p),g.2))

theorem resolve_right (p : Query) : (resolve p).1.2 = p.1.1.2 ∧ rightPhases (resolve p) = rightPhases p.1 := by
  simp [resolve,rightPhases,List.flatMap_map,Function.comp_def]

theorem resolve_leftCount (p : Query) : leftCount (resolve p) = leftCount p.1 := by
  simp [leftCount,resolve,List.map_map,Function.comp_def]

theorem resolve_exact {p : Query} (right : RightFree p.1 p.2) (a : Nat → Bool) :
    eval (resolve p) a = true ↔ ∃ b : Bool, eval p.1 (Function.update a p.2 b) = true := by
  have branchEval (fs : List (CNF Nat)) :
      (fs.any fun f => (BoundedPivot.output (branch p f)).eval a) =
        (restrictPool p.2 (header p).1 fs).any (·.eval a) := by
    apply Bool.eq_iff_iff.mpr
    rw [restrictPool_exact]
    simp only [List.any_eq_true,BoundedPivot.output_exact,branch,
      CNF.eval_append,Bool.and_eq_true]
    exact ⟨fun ⟨f,hf,b,base,h⟩ => ⟨b,base,f,hf,h⟩,
      fun ⟨b,base,f,hf,h⟩ => ⟨f,hf,b,base,h⟩⟩
  have same : eval (resolve p) a = eval (projectLeft p) a := by
    simp only [header] at branchEval
    simp only [resolve,projectLeft,header,eval,List.any_map,Function.comp_def,evalGroup,branchEval]
  rw [same]
  exact projectLeft_exact right a

private theorem branch_scope {p : Query} {f : CNF Nat} {v : Nat}
    (hv : v ∈ (BoundedPivot.output (branch p f)).vars) : v ∈ p.1.1.1.vars ∨ v ∈ f.vars := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
  have hit := BoundedPivot.output_literals (List.mem_flatten.mpr ⟨r,hr,hb⟩)
  have inBranch : v ∈ (branch p f).1.vars := by
    obtain ⟨r',hr',hb'⟩ := List.mem_flatten.mp hit
    exact CNF.mem_vars.mpr ⟨r',hr',b,hb'⟩
  change v ∈ ((header p).1 ++ f).vars at inBranch
  rcases append_vars.mp inBranch with left | own
  · obtain ⟨r',hr',b',hb'⟩ := CNF.mem_vars.mp left
    exact .inl (CNF.mem_vars.mpr ⟨r',(TwoTerminal.mem_local.mp hr').1,b',hb'⟩)
  · exact .inr own

theorem resolve_scope (p : Query) : leftNames (resolve p) ⊆ leftNames p.1 := by
  intro v hv
  apply mem_leftNames.mpr
  rcases mem_leftNames.mp hv with base | phases
  · obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp base
    exact .inl (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_outside.mp hr).1,b,hb⟩)
  · obtain ⟨g,hg,f,hf,used⟩ := phases
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hg
    obtain ⟨oldPhase,inOld,rfl⟩ := List.mem_map.mp hf
    rcases branch_scope used with base | own
    · exact .inl base
    · exact .inr ⟨old,listed,oldPhase,inOld,own⟩

theorem resolve_removes (p : Query) : p.2 ∉ leftNames (resolve p) := by
  intro hv
  rcases mem_leftNames.mp hv with base | phases
  · obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp base
    exact (TwoTerminal.mem_outside.mp hr).2 (p.2,b) hb List.mem_cons_self
  · obtain ⟨g,hg,f,hf,used⟩ := phases
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨oldPhase,_,rfl⟩ := List.mem_map.mp hf
    exact BoundedPivot.output_notMem (branch p oldPhase) used

theorem resolve_eliminates {p : Query} (_ok : admissible p = true) : p.2 ∉ leftNames (resolve p) :=
  resolve_removes p

def pick (s : Split) : Option Nat := (leftNames s).find? fun v => admissible (s,v)

theorem pick_spec {s : Split} {v : Nat} (found : pick s = some v) :
    v ∈ leftNames s ∧ admissible (s,v) = true :=
  ⟨List.mem_of_find?_eq_some found,List.find?_some (p := fun u => admissible (s,u)) found⟩

theorem pick_none {s : Split} : pick s = none ↔ ∀ v ∈ leftNames s, admissible (s,v) = false := by
  simp [pick,List.find?_eq_none]

def reduce (s : Split) : Split := (pick s).elim s (fun v => resolve (s,v))

theorem resolve_decreases {s : Split} {v : Nat} (active : v ∈ leftNames s) :
    (leftNames (resolve (s,v))).length < (leftNames s).length := by
  let S := (leftNames s).toFinset
  let T := (leftNames (resolve (s,v))).toFinset
  have sub : T ⊆ S := fun u hu => List.mem_toFinset.mpr (resolve_scope (s,v) (List.mem_toFinset.mp hu))
  have miss : v ∉ T := fun h => resolve_removes (s,v) (List.mem_toFinset.mp h)
  have strict : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => miss (eq ▸ List.mem_toFinset.mpr active)⟩
  have c := Finset.card_lt_card strict
  have n (q : Split) : (leftNames q).Nodup := CNF.nodup_distinctVars _
  change (leftNames (resolve (s,v))).toFinset.card < (leftNames s).toFinset.card at c
  rw [List.toFinset_card_of_nodup (n _),List.toFinset_card_of_nodup (n _)] at c
  exact c

theorem reduce_decreases {s : Split} {v : Nat} (found : pick s = some v) :
    (leftNames (reduce s)).length < (leftNames s).length := by
  simpa [reduce,found] using resolve_decreases (pick_spec found).1

def prepare (s : Split) : Split := reduce^[(leftNames s).length] s

theorem iterate_fixed {s : Split} (n : Nat) (enough : (leftNames s).length ≤ n) :
    pick (reduce^[n] s) = none := by
  induction n generalizing s with
  | zero =>
    have empty : leftNames s = [] := List.length_eq_zero_iff.mp (by omega)
    simp [pick,empty]
  | succ n ih =>
    cases found : pick s with
    | none =>
      have stable (m : Nat) : reduce^[m] s = s := by
        induction m with
        | zero => rfl
        | succ m step => rw [Function.iterate_succ_apply',step]; simp [reduce,found]
      rw [stable,found]
    | some v =>
      rw [Function.iterate_succ_apply]
      exact ih (by have less := reduce_decreases found; omega)

theorem prepare_fixed (s : Split) : pick (prepare s) = none := iterate_fixed _ le_rfl

theorem reduce_sat (s : Split) : (∃ a, eval (reduce s) a = true) ↔ ∃ a, eval s a = true := by
  cases found : pick s with
  | none => simp [reduce,found]
  | some v =>
    simp only [reduce,found,Option.elim_some]
    have ok := (admissible_iff.mp (pick_spec found).2).1
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨b,model⟩ := (resolve_exact ok a).mp h
      exact ⟨_,model⟩
    · rintro ⟨a,h⟩
      exact ⟨a,(resolve_exact ok a).mpr ⟨a v,by simpa only [Function.update_eq_self] using h⟩⟩

theorem prepare_sat (s : Split) : (∃ a, eval (prepare s) a = true) ↔ ∃ a, eval s a = true := by
  have whole (n : Nat) : (∃ a, eval (reduce^[n] s) a = true) ↔ ∃ a, eval s a = true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',reduce_sat,ih]
  exact whole _

end CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.resolve_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.prepare_fixed
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.prepare_sat
