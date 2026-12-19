import AnchorCoreReduction
import SupportBlindNative

/-! Pad the incidence neighborhoods while retaining every source assignment. -/
namespace ScopePadding

open Cslib.Logic.PL DistinctSupports SupportBlindReduction Finset

def fenceSize (cap : Nat) : Nat := cap + 10

def renamed (cap v : Nat) : Nat := fenceSize cap + v

theorem renamed_injective (cap : Nat) : Function.Injective (renamed cap) := by
  intro v w eq
  unfold renamed at eq
  omega

def triple (a b : Nat) : Clause Nat := [(0, true), (a, true), (b, true)]

def fence (cap : Nat) : CNF Nat :=
  (List.range (fenceSize cap)).flatMap fun b =>
    (List.range (b - 1)).map fun i => triple (i + 1) b

def spokes (cap v : Nat) : CNF Nat :=
  (List.range (fenceSize cap - 1)).map fun i => triple (i + 1) (renamed cap v)

def pad (cap : Nat) (f : CNF Nat) : CNF Nat :=
  (f.relabel (renamed cap) ++ f.distinctVars.flatMap (spokes cap)) ++ fence cap

theorem fence_mem (cap a b : Nat) (positive : 0 < a) (ordered : a < b) (within : b < fenceSize cap) :
    triple a b ∈ fence cap := by
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr within, List.mem_map.mpr ?_⟩
  exact ⟨a - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem spokes_mem (cap v a : Nat) (positive : 0 < a) (within : a < fenceSize cap) :
    triple a (renamed cap v) ∈ spokes cap v :=
  List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem fence_origin (cap : Nat) (c : Clause Nat) (mem : c ∈ fence cap) :
    ∃ a b, 0 < a ∧ a < b ∧ b < fenceSize cap ∧ c = triple a b := by
  obtain ⟨b, hb, present⟩ := List.mem_flatMap.mp mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp present
  have iBound := List.mem_range.mp hi
  exact ⟨i + 1, b, by omega, by omega, List.mem_range.mp hb, rfl⟩

theorem spokes_origin (cap v : Nat) (c : Clause Nat) (mem : c ∈ spokes cap v) :
    ∃ a, 0 < a ∧ a < fenceSize cap ∧ c = triple a (renamed cap v) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  have iBound := List.mem_range.mp hi
  exact ⟨i + 1, by omega, by omega, rfl⟩

theorem pad_origin (cap : Nat) (f : CNF Nat) (c : Clause Nat) (mem : c ∈ pad cap f) :
    c ∈ f.relabel (renamed cap) ∨ ∃ a b, 0 < a ∧ a < b ∧ c = triple a b := by
  rcases List.mem_append.mp mem with pref | last
  · rcases List.mem_append.mp pref with fromSource | fromSpoke
    · exact Or.inl fromSource
    · obtain ⟨v, _, inside⟩ := List.mem_flatMap.mp fromSpoke
      obtain ⟨a, positive, small, rfl⟩ := spokes_origin cap v _ inside
      exact Or.inr ⟨a, renamed cap v, positive, by unfold renamed; omega, rfl⟩
  · obtain ⟨a, b, positive, increasing, _, rfl⟩ := fence_origin cap _ last
    exact Or.inr ⟨a, b, positive, increasing, rfl⟩

private theorem source_no_zero (cap : Nat) (f : CNF Nat) (c : Clause Nat)
    (hc : c ∈ f.relabel (renamed cap)) : 0 ∉ support c := by
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp hc
  rw [support_relabel]
  intro h
  obtain ⟨v, _, same⟩ := Finset.mem_image.mp h
  unfold renamed fenceSize at same
  omega

private theorem triple_shape {a b : Nat} (positive : 0 < a) (ordered : a < b) :
    (triple a b).length = 3 ∧ (support (triple a b)).card = 3 := by
  refine ⟨rfl, ?_⟩
  have h0a : 0 ≠ a := by omega
  have h0b : 0 ≠ b := by omega
  have hab : a ≠ b := by omega
  rw [triple, support_triple, card_insert_of_notMem (by simp [h0a, h0b]),
    card_insert_of_notMem (by simp [hab]), card_singleton]

private theorem triple_support_unique {a b c d : Nat}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (eq : support (triple a b) = support (triple c d)) : triple a b = triple c d := by
  simp only [triple, support_triple] at eq
  have getB : b ∈ ({0, c, d} : Finset Nat) := eq ▸ (by simp)
  have getD : d ∈ ({0, a, b} : Finset Nat) := eq.symm ▸ (by simp)
  simp only [mem_insert, mem_singleton] at getB getD
  have sameLast : b = d := by omega
  subst d
  have getA : a ∈ ({0, c, b} : Finset Nat) := eq ▸ (by simp)
  simp only [mem_insert, mem_singleton] at getA
  have sameNext : a = c := by omega
  rw [sameNext]

theorem pad_shape (cap : Nat) (f : CNF Nat) (shape : DistinctThree f) :
    DistinctThree (pad cap f) := by
  have old := distinct_relabel _ (renamed_injective cap) f shape
  constructor
  · intro c hc
    rcases pad_origin cap f c hc with fromSource | ⟨a, b, ha, hb, rfl⟩
    · exact old.1 _ fromSource
    · exact triple_shape ha hb
  · intro c hc d hd eq
    rcases pad_origin cap f c hc with srcC | ⟨a, b, ha, hab, rfl⟩ <;>
      rcases pad_origin cap f d hd with srcD | ⟨x, y, hx, hxy, rfl⟩
    · exact old.2 _ srcC _ srcD eq
    · exact (source_no_zero cap f c srcC (eq.symm ▸ (by simp [triple, support_triple]))).elim
    · exact (source_no_zero cap f d srcD (eq ▸ (by simp [triple, support_triple]))).elim
    · exact triple_support_unique ha hab hx hxy eq

/-- The padding has a uniform extension that does not inspect the source assignment. -/
def lift (cap : Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v < fenceSize cap then true else a (v - fenceSize cap)

theorem lift_read (cap : Nat) (a : Nat → Bool) : lift cap a ∘ renamed cap = a := by
  funext v
  have h : ¬ fenceSize cap + v < fenceSize cap := by omega
  simp [lift, renamed, h]

theorem lift_eval (cap : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (pad cap f).eval (lift cap a) = f.eval a := by
  have zero : lift cap a 0 = true := by simp [lift, fenceSize]
  have added (asRows : CNF Nat) (form : ∀ c ∈ asRows, ∃ u v, c = triple u v) :
      asRows.eval (lift cap a) = true := by
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro c member
    obtain ⟨u, v, rfl⟩ := form c member
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨(0, true), by simp [triple], zero⟩
  have linkSat : CNF.eval (lift cap a) (f.distinctVars.flatMap (spokes cap)) = true := by
    apply added
    intro c member
    obtain ⟨v, _, row⟩ := List.mem_flatMap.mp member
    obtain ⟨u, _, _, eq⟩ := spokes_origin cap v c row
    exact ⟨u, renamed cap v, eq⟩
  have blockSat : (fence cap).eval (lift cap a) = true := by
    apply added
    intro c member
    obtain ⟨u, v, _, _, _, eq⟩ := fence_origin cap c member
    exact ⟨u, v, eq⟩
  simp [pad, lift_read, linkSat, blockSat]

theorem model_project (cap : Nat) (f : CNF Nat) (a : Nat → Bool)
    (model : (pad cap f).eval a = true) : f.eval (a ∘ renamed cap) = true := by
  simp only [pad, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at model
  exact model.1.1

theorem pad_sat (cap : Nat) (f : CNF Nat) : (pad cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, model⟩
    exact ⟨a ∘ renamed cap, model_project cap f a model⟩
  · rintro ⟨a, model⟩
    exact ⟨lift cap a, (lift_eval cap f a).trans model⟩

def setHub (v : Nat) : Option Bool := if v = 0 then some true else none

theorem hub_pure (cap : Nat) (f : CNF Nat) :
    (0 : Nat) ∈ (pad cap f).vars ∧ ∀ c ∈ pad cap f, (0, false) ∉ c := by
  constructor
  · have attached : triple 1 2 ∈ pad cap f :=
      List.mem_append_right _ (fence_mem cap 1 2 (by decide) (by decide) (by simp [fenceSize]))
    exact CNF.mem_vars.mpr ⟨_, attached, true, by simp [triple]⟩
  · intro c hc
    rcases pad_origin cap f c hc with source | ⟨a, b, _, _, rfl⟩
    · intro ht
      exact source_no_zero cap f c source (support_mem.mpr ⟨(0, false), ht, rfl⟩)
    · simp [triple]

theorem hub_recovers (cap : Nat) (f : CNF Nat) :
    (pad cap f).restrictBy setHub = f.relabel (renamed cap) := by
  let source := f.relabel (renamed cap)
  have noHub (c : Clause Nat) (hc : c ∈ source) (l : Literal Nat) (hl : l ∈ c) : setHub l.1 = none := by
    have other : l.1 ≠ 0 := fun eq => source_no_zero cap f c hc (support_mem.mpr ⟨l, hl, eq⟩)
    simp [setHub, other]
  let keep : Clause Nat → Bool := fun c => decide (∀ l ∈ c, setHub l.1 ≠ some l.2)
  have keepSource : source.filter keep = source := List.filter_eq_self.mpr (by
    intro c hc
    exact decide_eq_true fun l hl => by simp [noHub c hc l hl])
  have drop (added : CNF Nat) (rows : ∀ c ∈ added, ∃ a b, c = triple a b) : added.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc kept
    obtain ⟨a, b, rfl⟩ := rows c hc
    have test := (of_decide_eq_true kept) (0, true) (by simp [triple])
    simp [setHub] at test
  have dropSpokes : (f.distinctVars.flatMap (spokes cap)).filter keep = [] := drop _ (by
    intro c hc
    obtain ⟨v, _, fromSpoke⟩ := List.mem_flatMap.mp hc
    obtain ⟨a, _, _, row⟩ := spokes_origin cap v c fromSpoke
    exact ⟨a, renamed cap v, row⟩)
  have dropFence : (fence cap).filter keep = [] := drop _ (by
    intro c hc
    obtain ⟨a, b, _, _, _, row⟩ := fence_origin cap c hc
    exact ⟨a, b, row⟩)
  change (((source ++ f.distinctVars.flatMap (spokes cap)) ++ fence cap).filter keep).map
      (List.filter fun l => decide (setHub l.1 = none)) = source
  rw [List.filter_append, List.filter_append, keepSource, dropSpokes, dropFence, List.append_nil, List.append_nil]
  calc
    _ = source.map id := List.map_inj_left.mpr (by
      intro c hc
      exact List.filter_eq_self.mpr fun l hl => decide_eq_true (noHub c hc l hl))
    _ = source := List.map_id source

theorem pad_clause_count (cap : Nat) (f : CNF Nat) :
    (pad cap f).length = f.length + f.numVars * (fenceSize cap - 1) + (fence cap).length := by
  have links (vs : List Nat) : (vs.flatMap (spokes cap)).length = vs.length * (fenceSize cap - 1) := by
    induction vs with
    | nil => simp
    | cons v tail ih => simp [spokes, ih, Nat.succ_mul, Nat.add_comm]
  simp [pad, CNF.relabel, links, CNF.length_distinctVars, Nat.add_assoc]

end ScopePadding

#print axioms ScopePadding.pad_shape
#print axioms ScopePadding.lift_eval
#print axioms ScopePadding.pad_sat
#print axioms ScopePadding.pad_clause_count
#print axioms ScopePadding.hub_recovers
