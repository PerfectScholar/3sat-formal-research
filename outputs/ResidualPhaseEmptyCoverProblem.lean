import ResidualPhaseEmptyCoverHard
import ResidualBinarySubclause

namespace CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover

open Cslib.Logic.PL Cslib.Complexity
open Symbolic (Cut faces inside outside selected demand_iff active_clause legal_iff_implications)
open WideAuxiliary.JointBoundary.GuardTable (active rowGuard)

abbrev Query := Cut × Unate.Phases × CNF Nat

def Scoped (cut : Cut) (f : CNF Nat) : Prop := ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ cut

def Units (f : CNF Nat) : Prop := ∀ c ∈ f, c.length = 1

def Misses (q : Query) : Prop :=
  ∃ b : Context q.1.toFinset, (∅ : Row) ∈ minimal (faces q.1 q.2.1 b) ∧
    ∀ g ∈ q.2.2, ¬ active (rowGuard q.1.toFinset g) b

structure Conditions (q : Query) : Prop where
  scopeLeft : Scoped q.1 q.2.1.1
  scopeRight : Scoped q.1 q.2.1.2
  scopeGuards : Scoped q.1 q.2.2
  unitsLeft : Units q.2.1.1
  unitsRight : Units q.2.1.2
  leftSat : q.2.1.1.Satisfiable
  rightSat : q.2.1.2.Satisfiable
  distinctModels : ∀ a : Nat → Bool, q.2.1.1.eval a = true → q.2.1.2.eval a = false
  movable : ∀ v : Nat, ∃ a b : Nat → Bool, Unate.model q.2.1 a ∧ Unate.model q.2.1 b ∧
    a v = false ∧ b v = true
  width : ∀ g ∈ q.2.2, g.length ≤ 3
  legal : ∀ g ∈ q.2.2, Legal (faces q.1 q.2.1) ⟨∅,rowGuard q.1.toFinset g⟩
  binarySummary : ∃ f : CNF Nat, Symbolic.Binary f ∧ ∀ a, f.eval a = true ↔ Unate.model q.2.1 a

abbrev Promised := {q : Query // Conditions q}

private theorem selected_of_scoped {cut : Cut} {f : CNF Nat} (scope : Scoped cut f) :
    selected cut [] f = f := by
  have out (r : Clause Nat) (hr : r ∈ f) : outside cut r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l seen
    have away := (List.mem_filter.mp seen).2
    change (!cut.contains l.1) = true at away
    rw [List.contains_iff_mem.mpr (scope r hr l (List.mem_filter.mp seen).1)] at away
    contradiction
  have keep (r : Clause Nat) (hr : r ∈ f) : inside cut r = r :=
    List.filter_eq_self.mpr fun l hl => List.contains_iff_mem.mpr (scope r hr l hl)
  have filtered : f.filter (fun r => (outside cut r).all ([] : Clause Nat).contains) = f :=
    List.filter_eq_self.mpr fun r hr => by rw [out r hr]; rfl
  rw [selected,filtered]
  calc
    f.map (inside cut) = f.map id := List.map_congr_left keep
    _ = f := List.map_id _

private theorem fails_empty_iff {q : Query} (l : Scoped q.1 q.2.1.1) (r : Scoped q.1 q.2.1.2)
    (a : Nat → Bool) :
    (∅ : Row) ∈ minimal (faces q.1 q.2.1 (phaseOf q.1.toFinset a)) ↔ ¬ Unate.model q.2.1 a := by
  have law := demand_iff q.1 q.2.1 [] a
  simp only [List.toFinset_nil,selected_of_scoped l,selected_of_scoped r,Symbolic.repairsHold] at law
  rw [law,Unate.model,not_or]
  cases e : q.2.1.1.eval a <;> cases d : q.2.1.2.eval a <;> simp

theorem misses_iff {q : Query} (l : Scoped q.1 q.2.1.1) (r : Scoped q.1 q.2.1.2)
    (sc : Scoped q.1 q.2.2) :
    Misses q ↔ ∃ a : Nat → Bool, q.2.2.eval a = true ∧ ¬ Unate.model q.2.1 a := by
  constructor
  · rintro ⟨b,need,off⟩
    let a := paste b (fun _ => false)
    have phase : phaseOf q.1.toFinset a = b := phaseOf_paste ..
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,(fails_empty_iff l r a).mp (phase.symm ▸ need)⟩
    intro g hg
    exact Bool.eq_true_of_not_eq_false fun bad => off g hg (phase ▸ (active_clause (sc g hg) a).mpr bad)
  · rintro ⟨a,yes,no⟩
    refine ⟨phaseOf q.1.toFinset a,(fails_empty_iff l r a).mpr no,fun g hg active => ?_⟩
    have off := (active_clause (sc g hg) a).mp active
    exact Bool.false_ne_true (off.symm.trans ((CNF.eval_eq_true_iff ..).mp yes g hg))

def image (f : CNF Nat) : Query := (cut f,phases f,proposed f)

theorem image_conditions (f : CNF Nat) : Conditions (image f) := by
  have covered (b : Bool) : Scoped (cut f) (dormant f b) := by
    intro c hc l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    have eq := List.mem_singleton.mp hl
    exact eq.symm ▸ List.mem_append_left _ hv
  have source (b : Bool) : Units (dormant f b) := by
    intro c hc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    rfl
  have sc : Scoped (cut f) (proposed f) := fun c hc l hl =>
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨c,hc,hl⟩))
  have constModel (b : Bool) : (dormant f b).eval (fun _ => b) = true :=
    (dormant_eval ..).mpr fun _ _ => rfl
  refine ⟨covered false,covered true,sc,source false,source true,
    ⟨_,constModel false⟩,⟨_,constModel true⟩,?_,?_,proposed_width f,?_,exactBinary f,
    exactBinary_width f,exactBinary_spec f⟩
  · intro a left
    apply Bool.eq_false_of_not_eq_true
    intro right
    have first := (dormant_eval f false a).mp left 0 (by simp [names])
    have second := (dormant_eval f true a).mp right 0 (by simp [names])
    exact Bool.false_ne_true (first.symm.trans second)
  · intro v
    exact ⟨fun _ => false,fun _ => true,Or.inl (constModel false),Or.inr (constModel true),rfl,rfl⟩
  · intro g hg
    have valid := (legal_iff_implications (cut f) (phases f) [] g (sc g hg))
    apply valid.mpr
    change (∀ a, (selected (cut f) [] (dormant f false)).eval a = true → g.eval a = true) ∧
      (∀ a, (selected (cut f) [] (dormant f true)).eval a = true → g.eval a = true)
    rw [selected_of_scoped (covered false),selected_of_scoped (covered true)]
    exact ⟨fun a pass => (CNF.eval_eq_true_iff ..).mp (dormant_proposed f false a pass) g hg,
      fun a pass => (CNF.eval_eq_true_iff ..).mp (dormant_proposed f true a pass) g hg⟩

theorem image_misses (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    Misses (image f) ↔ f.Satisfiable :=
  let h := image_conditions f
  (misses_iff h.scopeLeft h.scopeRight h.scopeGuards).trans (counter_iff f width)

theorem complete_iff_exact (q : Promised) :
    (¬ Misses q.val) ↔ ∀ a, q.val.2.2.eval a = true ↔ Unate.model q.val.2.1 a := by
  rw [misses_iff q.property.scopeLeft q.property.scopeRight q.property.scopeGuards]
  constructor
  · intro complete a
    refine ⟨fun yes => ?_,fun model => ?_⟩
    · classical
      by_contra bad
      exact complete ⟨a,yes,bad⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro g hg
      have entailed := (legal_iff_implications _ _ [] g (q.property.scopeGuards g hg)).mp (q.property.legal g hg)
      rw [selected_of_scoped q.property.scopeLeft,selected_of_scoped q.property.scopeRight] at entailed
      exact model.elim (entailed.1 a) (entailed.2 a)
  · rintro exactRep ⟨a,yes,no⟩
    exact no ((exactRep a).mp yes)

theorem guards_have_binary_subclause {q : Promised} {g : Clause Nat} (used : g ∈ q.val.2.2) :
    ∃ r : Clause Nat, r.length ≤ 2 ∧ r ⊆ g ∧ ∀ a, Unate.model q.val.2.1 a → r.eval a = true := by
  obtain ⟨f,width,exactRep⟩ := q.property.binarySummary
  have legal := (legal_iff_implications _ _ [] g (q.property.scopeGuards g used)).mp (q.property.legal g used)
  rw [selected_of_scoped q.property.scopeLeft,selected_of_scoped q.property.scopeRight] at legal
  have bound : BinarySubclause.Entails f g := fun a sat =>
    ((exactRep a).mp sat).elim (legal.1 a) (legal.2 a)
  obtain ⟨r,small,sub,ent⟩ := (BinarySubclause.entailment_has_binary_subclause width g).mp bound
  exact ⟨r,small,sub,fun a model => ent a ((exactRep a).mpr model)⟩

def negatedUnits (f : CNF Nat) : Clause Nat := f.flatten.map Unate.flip

private theorem negatedUnits_eval {f : CNF Nat} (unit : Units f) (a : Nat → Bool) :
    (negatedUnits f).eval a = true ↔ f.eval a = false := by
  rw [Symbolic.clause_false_iff]
  constructor
  · intro yes
    obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨c,hc,hx⟩ := List.mem_flatten.mp hx
    have bad : x.eval a = false := by
      have p : (Unate.flip x).eval a = true := by simpa [Literal.eval] using val
      simpa [Unate.eval_flip] using p
    have short : c = [x] := by
      rcases c with _ | ⟨y,ys⟩
      · contradiction
      have z : ys = [] := by simpa using unit _ hc
      subst ys
      rw [List.mem_singleton.mp hx]
    exact ⟨c,hc,by simp [short,Clause.eval_cons,Clause.eval_nil,bad]⟩
  · rintro ⟨c,hc,bad⟩
    rcases c with _ | ⟨x,tail⟩
    · have p := unit _ hc
      simp at p
    · have z : tail = [] := by simpa using unit _ hc
      subst tail
      have value : x.eval a = false := by simpa [Clause.eval_cons,Clause.eval_nil] using bad
      have flipped : (Unate.flip x).eval a = true := by simp [Unate.eval_flip,value]
      exact (Clause.eval_eq_true_iff ..).mpr ⟨Unate.flip x,
        List.mem_map_of_mem (List.mem_flatten.mpr ⟨[x],hc,by simp⟩),by simpa [Literal.eval] using flipped⟩

def satQuery (q : Query) : CNF Nat := q.2.2 ++ [negatedUnits q.2.1.1,negatedUnits q.2.1.2]

theorem satQuery_exact (q : Promised) : (satQuery q.val).Satisfiable ↔ Misses q.val := by
  rw [misses_iff q.property.scopeLeft q.property.scopeRight q.property.scopeGuards]
  apply exists_congr
  intro a
  simp only [satQuery,CNF.eval_append,Bool.and_eq_true,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    negatedUnits_eval q.property.unitsLeft,negatedUnits_eval q.property.unitsRight,Unate.model,not_or]
  cases q.val.2.1.1.eval a <;> cases q.val.2.1.2.eval a <;> simp

end CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover
