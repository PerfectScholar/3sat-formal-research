import ResidualPhaseSubclauseNative

namespace CanonicalResidual.LiteralSelector

open Cslib.Logic.PL
open BoundedPivot (Input phase)

def guard (s : Literal Nat) (b : Bool) : Literal Nat := (s.1,b == s.2)

def test (p : Input) (s : Literal Nat) (b : Bool) : Bool :=
  JointPivot.implies ([guard s b] :: ContextualBinaryPivot.withFrame p (!b),phase p b)

def accepts (p : Input) (s : Literal Nat) : Bool :=
  (s.1 != p.2) && (test p s false && test p s true)

private theorem guard_eval (s : Literal Nat) (b : Bool) (a : Nat → Bool) :
    (guard s b).eval a = (s.eval a == b) := by
  rcases s with ⟨v,sign⟩
  cases sign <;> cases b <;> cases value : a v <;> simp [guard,Literal.eval,value]

private theorem withFrame_binary {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) (b : Bool) :
    ∀ r ∈ ContextualBinaryPivot.withFrame p b, r.length ≤ 2 :=
  ContextualBinaryPivot.phases_binary wide _ (by cases b <;> simp [ContextualBinaryPivot.phases])

theorem test_spec {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) (s : Literal Nat) (b : Bool) :
    test p s b = true ↔ ∀ a : Nat → Bool, s.eval a = b →
      (ContextualBinaryPivot.frame p).eval a = true → (phase p (!b)).eval a = true → (phase p b).eval a = true := by
  have source : ∀ r ∈ [guard s b] :: ContextualBinaryPivot.withFrame p (!b), r.length ≤ 2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | tail
    · simp
    · exact withFrame_binary wide (!b) r tail
  rw [test,JointPivot.implies_spec _ _ source]
  simp only [CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,guard_eval,
    beq_iff_eq,ContextualBinaryPivot.withFrame,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun h a sign frame other => h a ⟨sign,frame,other⟩,
    fun h a ⟨sign,frame,other⟩ => h a sign frame other⟩

theorem selector_iff {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) (s : Literal Nat) :
    accepts p s = true ↔ s.1 ≠ p.2 ∧ ∀ a : Nat → Bool, (ContextualBinaryPivot.frame p).eval a = true →
      ((phase p (s.eval a)).eval a = true ↔ ∃ b : Bool, (phase p b).eval a = true) := by
  simp only [accepts,Bool.and_eq_true,bne_iff_ne,test_spec wide]
  constructor
  · rintro ⟨apart,low,high⟩
    refine ⟨apart,fun a frame => ⟨fun good => ⟨s.eval a,good⟩,?_⟩⟩
    rintro ⟨b,hb⟩
    cases choice : s.eval a <;> cases b
    · exact hb
    · exact low a choice frame hb
    · exact high a choice frame hb
    · exact hb
  · rintro ⟨apart,h⟩
    refine ⟨apart,?_,?_⟩
    · intro a choice frame alt
      simpa only [choice] using (h a frame).mpr ⟨true,alt⟩
    · intro a choice frame alt
      simpa only [choice] using (h a frame).mpr ⟨false,alt⟩

def localRewrite (v : Nat) (s l : Literal Nat) : Literal Nat :=
  if l.1 == v then guard s l.2 else l

def substituted (p : Input) (s : Literal Nat) : CNF Nat := p.1.map fun r => r.map (localRewrite p.2 s)

def output (p : Input) (s : Literal Nat) : CNF Nat := WidthThreeProjection.clean (substituted p s)

private theorem rewrite_eval (v : Nat) (s l : Literal Nat) (a : Nat → Bool) :
    (localRewrite v s l).eval a = l.eval (Function.update a v (s.eval a)) := by
  obtain ⟨u,b⟩ := l
  by_cases name : u = v
  · subst u
    rw [show localRewrite v s (v,b) = guard s b by simp [localRewrite],guard_eval]
    change (s.eval a == b) = (Function.update a v (s.eval a) v == b)
    simp
  · simp [localRewrite,Literal.eval,name]

theorem substituted_eval (p : Input) (s : Literal Nat) (a : Nat → Bool) :
    (substituted p s).eval a = p.1.eval (Function.update a p.2 (s.eval a)) := by
  have rows (r : Clause Nat) : Clause.eval a (r.map (localRewrite p.2 s)) =
      r.eval (Function.update a p.2 (s.eval a)) := by
    induction r with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons,Clause.eval_cons,rewrite_eval,ih]
  rw [Bool.eq_iff_iff,substituted,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [rows]

theorem output_exact {p : Input} {s : Literal Nat} (wide : ∀ r ∈ p.1, r.length ≤ 3) (check : accepts p s = true)
    (a : Nat → Bool) : (output p s).eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true := by
  have outside (b : Bool) : (BoundedPivot.outsideRows p).eval (Function.update a p.2 b) =
      (BoundedPivot.outsideRows p).eval a := by
    rw [← CNF.eval_restrict,CNF.restrict_eq_self_of_notMem_vars (BoundedPivot.outside_notMem p)]
  have split (b : Bool) : p.1.eval (Function.update a p.2 b) = true ↔
      (phase p b).eval a = true ∧ (BoundedPivot.outsideRows p).eval a = true := by
    rw [BoundedPivot.phase,CNF.eval_restrict,← outside b]
    exact PairProjection.eval_filter_split _ _ _
  rw [output,WidthThreeProjection.clean_eval,substituted_eval,split]
  constructor
  · intro yes
    exact ⟨s.eval a,(split _).mpr yes⟩
  · rintro ⟨b,model⟩
    obtain ⟨phaseModel,out⟩ := (split b).mp model
    have base : (ContextualBinaryPivot.frame p).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun _ hr => (CNF.eval_eq_true_iff ..).mp out _ (List.mem_filter.mp hr).1
    exact ⟨((selector_iff wide s).mp check).2 a base |>.mpr ⟨b,phaseModel⟩,out⟩

theorem output_shape {p : Input} {s : Literal Nat} :
    (output p s).length ≤ p.1.length ∧ ((output p s).map List.length).sum ≤ (p.1.map List.length).sum := by
  have selected : (output p s).Sublist (GuardSupport.SourceProjection.tidy (substituted p s)) := List.dedup_sublist _
  have shape : ((GuardSupport.SourceProjection.tidy (substituted p s)).map List.length).Sublist
      ((substituted p s).map fun r => r.dedup.length) := by
    unfold GuardSupport.SourceProjection.tidy HornPair.clean
    simp only [List.map_map,Function.comp_def]
    exact (List.filter_sublist : (_ : CNF Nat).Sublist (substituted p s)).map _
  have sum_bound (f : CNF Nat) : (f.map fun r => r.dedup.length).sum ≤ (f.map List.length).sum := by
    induction f with
    | nil => simp
    | cons r rest ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (List.dedup_sublist r).length_le ih
  obtain ⟨rows,literals⟩ := And.intro (selected.length_le.trans (by
    unfold GuardSupport.SourceProjection.tidy HornPair.clean
    exact List.length_map _ |>.le.trans List.filter_sublist.length_le))
    ((GuardSupport.Folding.sum_le_of_sublist (selected.map _)).trans
      ((GuardSupport.Folding.sum_le_of_sublist shape).trans (sum_bound (substituted p s))))
  exact ⟨by simpa [substituted] using rows,by simpa [substituted,List.map_map,Function.comp_def] using literals⟩

theorem output_name {p : Input} {s : Literal Nat} (different : s.1 ≠ p.2) {w : Nat}
    (used : w ∈ (output p s).vars) : (w ∈ p.1.vars ∨ w = s.1) ∧ w ≠ p.2 := by
  obtain ⟨r,hr,b,found⟩ := CNF.mem_vars.mp used
  have occurs := WidthThreeProjection.clean_literals _ (List.mem_flatten.mpr ⟨r,hr,found⟩)
  obtain ⟨r',hr',inside⟩ := List.mem_flatten.mp occurs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr'
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp inside
  by_cases name : l.1 = p.2
  · have same : s.1 = w := by simpa [localRewrite,name,guard] using congrArg (fun z : Literal Nat => z.1) eq
    exact ⟨Or.inr same.symm,same ▸ different⟩
  · have same : l.1 = w := by simpa [localRewrite,name] using congrArg (fun z : Literal Nat => z.1) eq
    exact ⟨Or.inl (CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa [← same] using hl⟩),same ▸ name⟩

end CanonicalResidual.LiteralSelector

#print axioms CanonicalResidual.LiteralSelector.selector_iff
#print axioms CanonicalResidual.LiteralSelector.output_exact
