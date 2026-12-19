import ResidualCrossingCore

/-! Projection when each crossing contains one freely assignable right variable. -/
namespace CanonicalResidual.CrossingProjection

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime

/-- Left tails behind a positive occurrence, then behind a negative occurrence of one port. -/
abbrev Port := CNF Nat × CNF Nat

/-- Constraints wholly on the left, followed by independent right ports at list indices. -/
abbrev Instance := CNF Nat × List Port

def resolve (p : Port) : CNF Nat := p.1.flatMap fun c => p.2.map (c ++ ·)

def project (f : Instance) : CNF Nat := f.1 ++ f.2.flatMap resolve

def Feasible (f : Instance) (a : Nat → Bool) : Prop :=
  ∃ bits : Nat → Bool, f.1.eval a = true ∧
    ∀ (i : Nat) (hi : i < f.2.length),
      if bits i then f.2[i].2.eval a = true else f.2[i].1.eval a = true

/-- If the positive occurrences already hold on the left, keep the port false. -/
def witness (f : Instance) (a : Nat → Bool) (i : Nat) : Bool :=
  !((f.2.getD i ([], [])).1.eval a)

private theorem row_append (a : Nat → Bool) (c d : Clause Nat) :
    (c ++ d : Clause Nat).eval a = (c.eval a || d.eval a) := by
  induction c with
  | nil => simp [Clause.eval_nil]
  | cons l c ih =>
    simp only [List.cons_append, Clause.eval_cons, ih, Bool.or_assoc]

theorem eval_resolve (p : Port) (a : Nat → Bool) :
    (resolve p).eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true := by
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro all
    by_cases left : ∀ c ∈ p.1, c.eval a = true
    · exact Or.inl left
    · obtain ⟨c,no⟩ := not_forall.mp left
      obtain ⟨hc,failed⟩ := not_imp.mp no
      refine Or.inr fun d hd => ?_
      have yes := all (c ++ d) (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩)
      simpa [row_append, Bool.eq_false_iff.mpr failed] using yes
  · intro either r hr
    obtain ⟨c,hc,rest⟩ := List.mem_flatMap.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp rest
    rcases either with left | right
    · simp [row_append, left c hc]
    · simp [row_append, right d hd]

private theorem eval_project (f : Instance) (a : Nat → Bool) :
    (project f).eval a = true ↔ f.1.eval a = true ∧ ∀ p ∈ f.2, (resolve p).eval a = true := by
  rw [project, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]

theorem witness_sound (f : Instance) (a : Nat → Bool) (yes : (project f).eval a = true) :
    ∀ (i : Nat) (hi : i < f.2.length),
      if witness f a i then f.2[i].2.eval a = true else f.2[i].1.eval a = true := by
  intro i hi
  have either := (eval_resolve f.2[i] a).mp ((eval_project f a).mp yes |>.2 _ (List.getElem_mem hi))
  have lookup : f.2.getD i ([], []) = f.2[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  unfold witness
  rw [lookup]
  cases left : f.2[i].1.eval a
  · simpa [left] using either
  · simp

theorem project_iff (f : Instance) (a : Nat → Bool) : (project f).eval a = true ↔ Feasible f a := by
  constructor
  · intro yes
    exact ⟨witness f a, (eval_project f a).mp yes |>.1, witness_sound f a yes⟩
  · rintro ⟨bits,local_,all⟩
    refine (eval_project f a).mpr ⟨local_,fun p hp => ?_⟩
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hp
    subst p
    have condition := all i hi
    apply (eval_resolve f.2[i] a).mpr
    cases bit : bits i
    · exact Or.inl (by simpa [bit] using condition)
    · exact Or.inr (by simpa [bit] using condition)

theorem project_length (f : Instance) :
    (project f).length = f.1.length + (f.2.map fun p => p.1.length * p.2.length).sum := by
  have each (p : Port) : (resolve p).length = p.1.length * p.2.length := by
    simp [resolve, List.length_flatMap]
  simp only [project, List.length_append, List.length_flatMap, each]

theorem project_width (f : Instance) (k : Nat) (local_ : ∀ c ∈ f.1, c.length ≤ k)
    (tails : ∀ p ∈ f.2, ∀ c ∈ p.1, ∀ d ∈ p.2, c.length + d.length ≤ k) :
    ∀ c ∈ project f, c.length ≤ k := by
  intro r hr
  rcases List.mem_append.mp hr with left | emitted
  · exact local_ r left
  · obtain ⟨p,hp,where_⟩ := List.mem_flatMap.mp emitted
    obtain ⟨c,hc,rest⟩ := List.mem_flatMap.mp where_
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp rest
    simpa only [List.length_append] using tails p hp c hc d hd

abbrev encPort : Port ↪ List Bool := encPair encCNF encCNF
abbrev encInstance : Instance ↪ List Bool := encPair encCNF (encList encPort)

private abbrev encClause := encList (encPair encNat encBool)

theorem resolve_poly : ComputableInPolyTime resolve encPort encCNF := by
  have concat : ComputableInPolyTime
      (fun q : (Port × Clause Nat) × Clause Nat => q.1.2 ++ q.2)
      (encPair (encPair encPort encClause) encClause) encClause := by
    fun_prop
  have inner : ComputableInPolyTime
      (fun q : Port × Clause Nat => q.1.2.map (q.2 ++ ·)) (encPair encPort encClause) encCNF :=
    mapWithInput ((snd encCNF encCNF).comp (fst encPort encClause)) concat
  exact flatMapWithInput (fst encCNF encCNF) inner

theorem project_poly : ComputableInPolyTime project encInstance encCNF := by
  have ports := snd encCNF (encList encPort)
  have emit : ComputableInPolyTime (fun f : Instance => f.2.flatMap resolve) encInstance encCNF := by
    change ComputableInPolyTime (fun f : Instance => f.2.flatMap resolve) encInstance (encList encClause)
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
      (flatten encClause).comp ((ComputableInPolyTime.map resolve_poly).comp ports)
  exact listAppend' (fst encCNF (encList encPort)) emit

end CanonicalResidual.CrossingProjection

#print axioms CanonicalResidual.CrossingProjection.project_iff
#print axioms CanonicalResidual.CrossingProjection.project_length
#print axioms CanonicalResidual.CrossingProjection.project_width
#print axioms CanonicalResidual.CrossingProjection.project_poly
