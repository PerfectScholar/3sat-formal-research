import ResidualPhaseComponentDiscover
import SignedPropagationSubstitution

namespace CanonicalResidual.ProjectionWidth.CommonQuotient

open Cslib.Logic.PL
open Unate (Phases names model)
open SignedPropagationSubstitution (Substitution signedValue eval_rename_clause)

abbrev Plan := List (Nat × (Nat × Bool))

/-- The same signed relation must follow from each of the two phases. -/
def rows (u v : Nat) (flip : Bool) : CNF Nat :=
  [[(u,false),(v,!flip)],[(u,true),(v,flip)]]

theorem rows_eval (a : Nat → Bool) (u v : Nat) (flip : Bool) :
    (rows u v flip).eval a = true ↔ a u = signedValue (a v) flip := by
  cases hu : a u <;> cases hv : a v <;> cases flip <;>
    simp [rows,CNF.eval_cons,Clause.eval_cons,Literal.eval,signedValue,hu,hv]

def key (p : Phases) (u v : Nat) (flip : Bool) : Bool :=
  JointPivot.implies (p.1,rows u v flip) && JointPivot.implies (p.2,rows u v flip)

theorem key_exact {p : Phases} (shape : Implicate.Binary p) (u v : Nat) (flip : Bool) :
    key p u v flip = true ↔ ∀ a, model p a → a u = signedValue (a v) flip := by
  rw [key,Bool.and_eq_true,JointPivot.implies_spec _ _ shape.1,
    JointPivot.implies_spec _ _ shape.2]
  refine ⟨fun h a hm => (rows_eval a u v flip).mp ?_,fun h => ⟨?_,?_⟩⟩
  · exact hm.elim (h.1 a) (h.2 a)
  · exact fun a hm => (rows_eval a u v flip).mpr (h a (.inl hm))
  · exact fun a hm => (rows_eval a u v flip).mpr (h a (.inr hm))

def related (p : Phases) (u v : Nat) : Bool := key p u v false || key p u v true

theorem related_exact {p : Phases} (shape : Implicate.Binary p) (u v : Nat) :
    related p u v = true ↔ ∃ flip : Bool, ∀ a, model p a → a u = signedValue (a v) flip := by
  rw [related,Bool.or_eq_true, key_exact shape,key_exact shape]
  exact ⟨fun h => h.elim (⟨false,·⟩) (⟨true,·⟩),fun ⟨b,h⟩ => by cases b <;> tauto⟩

theorem related_self {p : Phases} (shape : Implicate.Binary p) (u : Nat) :
    related p u u = true :=
  (related_exact shape u u).mpr ⟨false,fun _ _ => rfl⟩

theorem related_symm {p : Phases} (shape : Implicate.Binary p) {u v : Nat}
    (h : related p u v = true) : related p v u = true := by
  obtain ⟨b,hb⟩ := (related_exact shape u v).mp h
  refine (related_exact shape v u).mpr ⟨b,fun a ha => ?_⟩
  have eq := hb a ha
  cases b <;> cases hu : a u <;> cases hv : a v <;> simp_all [signedValue]

theorem related_trans {p : Phases} (shape : Implicate.Binary p) {u v w : Nat}
    (h : related p u v = true) (j : related p v w = true) : related p u w = true := by
  obtain ⟨b,hb⟩ := (related_exact shape u v).mp h
  obtain ⟨c,hc⟩ := (related_exact shape v w).mp j
  refine (related_exact shape u w).mpr ⟨b != c,fun a ha => ?_⟩
  rw [hb a ha,hc a ha]
  cases b <;> cases c <;> cases a w <;> rfl

def active (p : Phases) : List Nat := (Component.union p).distinctVars

private theorem vars_append {f g : CNF Nat} {u : Nat} :
    u ∈ (f ++ g).vars ↔ u ∈ f.vars ∨ u ∈ g.vars := by
  simp only [CNF.mem_vars,List.mem_append]
  constructor
  · rintro ⟨r,hr,b,hb⟩
    exact hr.elim (fun h => .inl ⟨r,h,b,hb⟩) (fun h => .inr ⟨r,h,b,hb⟩)
  · intro h
    rcases h with ⟨r,hr,b,hb⟩ | ⟨r,hr,b,hb⟩
    · exact ⟨r,.inl hr,b,hb⟩
    · exact ⟨r,.inr hr,b,hb⟩

theorem mem_active {p : Phases} {u : Nat} : u ∈ active p ↔ u ∈ names p := by
  simp [active, Component.union, names, CNF.mem_distinctVars, vars_append]

def representative (p : Phases) (u : Nat) : Nat :=
  ((active p).find? (related p u)).getD u

def choose (p : Phases) (u : Nat) : Nat × Bool :=
  (representative p u,!key p u (representative p u) false)

theorem representative_valid {p : Phases} (shape : Implicate.Binary p) {u : Nat}
    (hu : u ∈ active p) :
    representative p u ∈ active p ∧ related p u (representative p u) = true := by
  unfold representative
  cases hit : (active p).find? (related p u) with
  | some v => exact ⟨List.mem_of_find?_eq_some hit,List.find?_some hit⟩
  | none => exact False.elim ((List.find?_eq_none.mp hit) u hu (related_self shape u))

theorem representative_same {p : Phases} (shape : Implicate.Binary p) {u v : Nat}
    (hu : u ∈ active p) (hv : v ∈ active p) :
    representative p u = representative p v ↔ related p u v = true := by
  constructor
  · intro same
    exact related_trans shape (representative_valid shape hu).2
      (related_symm shape (same ▸ (representative_valid shape hv).2))
  · intro h
    have hit : (active p).find? (related p u) = (active p).find? (related p v) := by
      apply List.find?_congr
      intro w _
      exact Bool.eq_iff_iff.mpr
        ⟨related_trans shape (related_symm shape h),related_trans shape h⟩
    unfold representative
    rw [hit]
    cases found : (active p).find? (related p v) with
    | some w => rfl
    | none =>
      exact ((List.find?_eq_none.mp found) v hv (related_self shape v)).elim

theorem choose_valid {p : Phases} (shape : Implicate.Binary p) {u : Nat}
    (hu : u ∈ active p) :
    (choose p u).1 ∈ active p ∧ key p u (choose p u).1 (choose p u).2 = true := by
  have h := representative_valid shape hu
  refine ⟨h.1,?_⟩
  have casesKey := h.2
  unfold related at casesKey
  cases eq : key p u (representative p u) false
  · simpa [choose,eq] using casesKey
  · simp [choose,eq]

def plan (p : Phases) : Plan := (active p).map fun u => (u,choose p u)

def lookup (s : Plan) (u : Nat) : Nat × Bool :=
  (((s.find? fun x => x.1 == u).map Prod.snd)).getD (u,false)

theorem lookup_plan {p : Phases} {u : Nat} (hu : u ∈ active p) :
    lookup (plan p) u = choose p u := by
  unfold lookup
  cases h : (plan p).find? (fun x => x.1 == u) with
  | none =>
    exact ((List.find?_eq_none.mp h) (u,choose p u) (List.mem_map_of_mem hu) (by simp)).elim
  | some entry =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have ok := List.find?_some h
    have hv : v = u := beq_iff_eq.mp (show (v == u) = true from ok)
    simp [hv]

def mapped (s : Substitution Nat) (f : CNF Nat) : CNF Nat :=
  f.map fun r => r.map (SignedPropagationSubstitution.rename s)

theorem mapped_eval (s : Substitution Nat) (f : CNF Nat) (a : Nat → Bool) :
    (mapped s f).eval a = f.eval (SignedPropagationSubstitution.restore s a) := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    change CNF.eval a (r.map (SignedPropagationSubstitution.rename s) :: mapped s rest) = _
    rw [CNF.eval_cons,CNF.eval_cons,eval_rename_clause,ih]

theorem mapped_width (s : Substitution Nat) {f : CNF Nat} {k : Nat}
    (h : ∀ r ∈ f, r.length ≤ k) : ∀ r ∈ mapped s f, r.length ≤ k := by
  intro r hr
  obtain ⟨old,seen,rfl⟩ := List.mem_map.mp (show r ∈ f.map _ from hr)
  simpa using h old seen

theorem mapped_vars (s : Substitution Nat) (f : CNF Nat) (v : Nat) :
    v ∈ (mapped s f).vars ↔ ∃ u ∈ f.vars, (s u).1 = v := by
  constructor
  · intro hv
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp (show r ∈ f.map _ from hr)
    obtain ⟨⟨u,sign⟩,used,hit⟩ := List.mem_map.mp lit
    exact ⟨u,CNF.mem_vars.mpr ⟨old,seen,sign,used⟩,congrArg Prod.fst hit⟩
  · rintro ⟨u,used,rfl⟩
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
    exact CNF.mem_vars.mpr ⟨r.map (SignedPropagationSubstitution.rename s),List.mem_map_of_mem hr,
      signedValue b (s u).2,List.mem_map_of_mem lit⟩

def reduceWith (s : Plan) (p : Phases) : Phases :=
  (mapped (lookup s) p.1,mapped (lookup s) p.2)

def reduce (p : Phases) : Phases := reduceWith (plan p) p

theorem reduce_names (p : Phases) (v : Nat) :
    v ∈ names (reduce p) ↔ ∃ u ∈ names p, (lookup (plan p) u).1 = v := by
  simp only [reduce,reduceWith,names,List.mem_append,CNF.mem_distinctVars,mapped_vars]
  constructor
  · exact fun h => h.elim (fun ⟨u,hu,hv⟩ => ⟨u,.inl hu,hv⟩) (fun ⟨u,hu,hv⟩ => ⟨u,.inr hu,hv⟩)
  · rintro ⟨u,hu,hv⟩
    exact hu.elim (fun h => .inl ⟨u,h,hv⟩) (fun h => .inr ⟨u,h,hv⟩)

theorem reduce_binary {p : Phases} (shape : Implicate.Binary p) : Implicate.Binary (reduce p) := by
  exact ⟨mapped_width _ shape.1,mapped_width _ shape.2⟩

theorem reduce_model (p : Phases) (a : Nat → Bool) :
    model (reduce p) a ↔ model p (SignedPropagationSubstitution.restore (lookup (plan p)) a) := by
  simp [model,reduce,reduceWith,mapped_eval]

def links (s : Plan) : CNF Nat :=
  s.flatMap fun entry => rows entry.1 entry.2.1 entry.2.2

theorem links_width {s : Plan} {r : Clause Nat} (hr : r ∈ links s) : r.length ≤ 2 := by
  obtain ⟨entry,_,h⟩ := List.mem_flatMap.mp hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact le_refl 2

theorem links_vars {p : Phases} (shape : Implicate.Binary p) :
    (links (plan p)).vars ⊆ names p := by
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  obtain ⟨entry,he,h⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  have scope : v = u ∨ v = (choose p u).1 := by
    rcases h with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at lit <;>
      exact lit.imp (congrArg Prod.fst) (congrArg Prod.fst)
  rcases scope with rfl | rfl
  · exact mem_active.mp hu
  · exact mem_active.mp (choose_valid shape hu).1

theorem links_eval (p : Phases) (a : Nat → Bool) :
    (links (plan p)).eval a = true ↔
      ∀ u ∈ names p, a u = SignedPropagationSubstitution.restore (lookup (plan p)) a u := by
  have rowsOK : (links (plan p)).eval a = true ↔
      ∀ u ∈ active p, a u = signedValue (a (choose p u).1) (choose p u).2 := by
    simp only [links,CNF.eval_flatMap_eq_true_iff,plan,List.forall_mem_map,rows_eval]
  rw [rowsOK]
  constructor
  · intro h u hu
    have live := mem_active.mpr hu
    rw [SignedPropagationSubstitution.restore,lookup_plan live]
    exact h u live
  · intro h u hu
    have chosen := h u (mem_active.mp hu)
    rwa [SignedPropagationSubstitution.restore,lookup_plan hu] at chosen

theorem model_links {p : Phases} (shape : Implicate.Binary p) {a : Nat → Bool}
    (hm : model p a) : (links (plan p)).eval a = true := by
  apply (links_eval p a).mpr
  intro u hu
  have live := mem_active.mpr hu
  rw [SignedPropagationSubstitution.restore,lookup_plan live]
  exact (key_exact shape u _ _).mp (choose_valid shape live).2 a hm

theorem glue_model (p : Phases) (a : Nat → Bool)
    (h : (links (plan p)).eval a = true) : model (reduce p) a ↔ model p a := by
  have eq := (links_eval p a).mp h
  have left : p.1.eval a = p.1.eval (SignedPropagationSubstitution.restore (lookup (plan p)) a) :=
    CNF.eval_congr (fun u hu => eq u (List.mem_append_left _ (CNF.mem_distinctVars.mpr hu)))
  have right : p.2.eval a = p.2.eval (SignedPropagationSubstitution.restore (lookup (plan p)) a) :=
    CNF.eval_congr (fun u hu => eq u (List.mem_append_right _ (CNF.mem_distinctVars.mpr hu)))
  rw [reduce_model,model,← left,← right]
  rfl

theorem glue_exact {p : Phases} (shape : Implicate.Binary p) {g : CNF Nat}
    (same : ∀ a, g.eval a = true ↔ model (reduce p) a) (a : Nat → Bool) :
    (links (plan p) ++ g).eval a = true ↔ model p a := by
  rw [CNF.eval_append,Bool.and_eq_true,same]
  exact ⟨fun ⟨hl,hg⟩ => (glue_model p a hl).mp hg,fun h =>
    ⟨model_links shape h,(glue_model p a (model_links shape h)).mpr h⟩⟩

theorem glue_vars {p : Phases} (shape : Implicate.Binary p) {g : CNF Nat}
    (scope : g.vars ⊆ names (reduce p)) : (links (plan p) ++ g).vars ⊆ names p := by
  intro v hv
  rw [vars_append] at hv
  rcases hv with hl | hg
  · exact links_vars shape hl
  · obtain ⟨u,hu,h⟩ := (reduce_names p v).mp (scope hg)
    rw [← h,lookup_plan (mem_active.mpr hu)]
    exact mem_active.mp (choose_valid shape (mem_active.mpr hu)).1

/-- Signed aliases can be contracted before testing exact width. The reverse direction
    restores their equations, which requires at least width two. -/
theorem representable_iff {p : Phases} (shape : Implicate.Binary p) {k : Nat} (wide : 2 ≤ k) :
    Representable k (names (reduce p)) (model (reduce p)) ↔ Representable k (names p) (model p) := by
  constructor
  · rintro ⟨g,hg,scope,same⟩
    refine ⟨links (plan p) ++ g,?_,glue_vars shape scope,glue_exact shape same⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (fun h => (links_width h).trans wide) (hg r)
  · rintro ⟨g,hg,scope,same⟩
    refine ⟨mapped (lookup (plan p)) g,mapped_width _ hg,?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,h⟩ := (mapped_vars _ _ _).mp hv
      exact (reduce_names p v).mpr ⟨u,scope hu,h⟩
    · intro a
      rw [mapped_eval,reduce_model,same]

def recognize (k : Nat) (p : Phases) : Option Bool :=
  if Mixed.binary p then Component.recognize k (reduce p) else none

theorem recognize_exact {p : Phases} {k : Nat} {b : Bool} (h : recognize k p = some b) :
    b = true ↔ Unate.WidthThree p := by
  unfold recognize at h
  split at h
  · rename_i yes
    exact (Component.recognize_exact h).trans (representable_iff ((Mixed.binary_spec p).mp yes) (by decide))
  · contradiction

theorem recognize_total {p : Phases} {k : Nat} (shape : Implicate.Binary p)
    (cap : ∀ q ∈ Component.discover (reduce p), (Mixed.impure (Implicate.pair q)).length ≤ k) :
    (recognize k p).isSome = true := by
  rw [recognize,ite_eq_left ((Mixed.binary_spec p).mpr shape)]
  exact Component.recognize_total (reduce_binary shape) cap

def summarizeWith (k : Nat) (q : Plan × Phases) : Option (CNF Nat) :=
  (Component.summarize k (reduceWith q.1 q.2)).map fun g => links q.1 ++ g

def summarize (k : Nat) (p : Phases) : Option (CNF Nat) :=
  if Mixed.binary p then summarizeWith k (plan p,p) else none

theorem summarize_exact {p : Phases} {k : Nat} {g : CNF Nat} (h : summarize k p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ names p ∧ ∀ a, g.eval a = true ↔ model p a := by
  unfold summarize at h
  split at h
  · rename_i binary
    have shape := (Mixed.binary_spec p).mp binary
    change (Component.summarize k (reduce p)).map (links (plan p) ++ ·) = some g at h
    cases found : Component.summarize k (reduce p) with
    | none => simp [found] at h
    | some f =>
      have hg : links (plan p) ++ f = g := by simpa [found] using h
      subst g
      obtain ⟨width,scope,same⟩ := Component.summarize_exact found
      refine ⟨fun r hr => (List.mem_append.mp hr).elim
        (fun hl => (links_width hl).trans (by decide)) (width r),glue_vars shape scope,glue_exact shape same⟩
  · contradiction

end CanonicalResidual.ProjectionWidth.CommonQuotient

#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.representative_same
#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.representable_iff
#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.recognize_total
#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.summarize_exact
