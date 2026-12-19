import ResidualThreeGuardMatchingScheduleNative
import ResidualPureSweep
import ResidualScopeGuardStarLinearNative

/-! Complementary wires preserve source assignments and provide redundant connections. -/
namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support support_mem support_triple)
open PinSummary.ExteriorScope.GuardMiddleCut

set_option maxHeartbeats 650000

def floor (k : Nat) := 2*(k+1)
def home (k x : Nat) := 2*x + floor k
def spare (k j : Nat) := home k j + 1
def left (i : Nat) := 2*i
def right (i : Nat) := 2*i+1

def anchors (k : Nat) (f : CNF Nat) : List Nat :=
  f.distinctVars.map (home k) ++ (List.range (k+1)).map (spare k)

def wire (i x : Nat) (b : Bool) : Clause Nat := [(x,b),(left i,b),(right i,b)]

def wires (k : Nat) (f : CNF Nat) : CNF Nat :=
  (List.range (k+1)).flatMap (fun i => (anchors k f).flatMap (fun x => [wire i x true,wire i x false]))

def pad (k : Nat) (f : CNF Nat) : CNF Nat := f.relabel (home k) ++ wires k f

theorem home_injective (k : Nat) : Function.Injective (home k) := by
  intro v w eq
  unfold home at eq
  omega

theorem spare_injective (k : Nat) : Function.Injective (spare k) := by
  intro v w eq
  apply home_injective k
  exact Nat.add_right_cancel eq

theorem anchor_far {k x : Nat} {f : CNF Nat} (h : x ∈ anchors k f) : floor k ≤ x := by
  unfold anchors at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    simp [home]
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    unfold spare home
    omega

theorem hub_small {k i : Nat} (h : i < k+1) : left i < floor k ∧ right i < floor k := by
  unfold left right floor
  omega

theorem home_anchor {k v : Nat} {f : CNF Nat} (h : v ∈ f.distinctVars) : home k v ∈ anchors k f :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem spare_anchor {k j : Nat} (f : CNF Nat) (h : j < k+1) : spare k j ∈ anchors k f :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr h))

theorem wire_mem {k i x : Nat} {f : CNF Nat} (hi : i < k+1) (hx : x ∈ anchors k f) (b : Bool) :
    wire i x b ∈ pad k f := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr ⟨x,hx,by cases b <;> simp⟩⟩

theorem row_view {k : Nat} {f : CNF Nat} {r : Clause Nat} (used : r ∈ pad k f) :
    r ∈ f.relabel (home k) ∨ ∃ i < k+1, ∃ x ∈ anchors k f, ∃ b,r = wire i x b := by
  rcases List.mem_append.mp used with source | extra
  · exact Or.inl source
  · obtain ⟨i,inside,tail⟩ := List.mem_flatMap.mp extra
    obtain ⟨x,hx,row⟩ := List.mem_flatMap.mp tail
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    exact Or.inr ⟨i,List.mem_range.mp inside,x,hx,row.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)⟩

theorem body_name {k : Nat} {f : CNF Nat} {r : Clause Nat} (body : r ∈ f.relabel (home k))
    {l : Literal Nat} (used : l ∈ r) : l.1 ∈ anchors k f := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp body
  obtain ⟨⟨v,b⟩,hl,rfl⟩ := List.mem_map.mp used
  exact home_anchor (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩))

theorem wire_names {i x : Nat} {b : Bool} {l : Literal Nat} (h : l ∈ wire i x b) :
    l.2 = b ∧ (l.1 = x ∨ l.1 = left i ∨ l.1 = right i) := by
  simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem every_name {k : Nat} {f : CNF Nat} {r : Clause Nat} (used : r ∈ pad k f)
    {l : Literal Nat} (has : l ∈ r) : l.1 ∈ anchors k f ∨ ∃ i < k+1,l.1 = left i ∨ l.1 = right i := by
  rcases row_view used with body | ⟨i,hi,x,hx,b,rfl⟩
  · exact Or.inl (body_name body has)
  · rcases (wire_names has).2 with eq | eq
    · exact .inl (eq.symm ▸ hx)
    · exact .inr ⟨i,hi,eq⟩

theorem wire_shape {k i x : Nat} {b : Bool} {f : CNF Nat} (hi : i < k+1) (hx : x ∈ anchors k f) :
    (wire i x b).length = 3 ∧ (support (wire i x b)).card = 3 := by
  have far := anchor_far hx
  obtain ⟨lh,rh⟩ := hub_small hi
  have apart : left i ≠ right i := by unfold left right; omega
  have new : x ∉ ({left i,right i} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨rfl,by rw [wire,support_triple,Finset.card_insert_of_notMem new,Finset.card_pair apart]⟩

theorem pad_shape {k : Nat} {f : CNF Nat} (linear : HornPair.LinearThree f) :
    ∀ r ∈ pad k f, r.length = 3 ∧ (support r).card = 3 := by
  intro r used
  rcases row_view used with body | ⟨i,hi,x,hx,b,rfl⟩
  · exact (StarConsequences.LinearEncoding.relabel_linear linear (home_injective k)).1 r body
  · exact wire_shape hi hx

theorem pad_both_signs (k : Nat) (f : CNF Nat) : PureSweep.BothSigns (pad k f) := by
  intro v live b
  obtain ⟨r,used,c,has⟩ := CNF.mem_vars.mp live
  rcases every_name used has with anchor | ⟨i,hi,e | e⟩
  · exact ⟨wire 0 v b,wire_mem (Nat.zero_lt_succ _) anchor b,List.mem_cons_self⟩
  · change v = left i at e
    exact ⟨wire i (spare k 0) b,wire_mem hi (spare_anchor f (Nat.zero_lt_succ _)) b,by simp [wire,e]⟩
  · change v = right i at e
    exact ⟨wire i (spare k 0) b,wire_mem hi (spare_anchor f (Nat.zero_lt_succ _)) b,by simp [wire,e]⟩

def extend (k : Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v < floor k then v % 2 == 0 else a (v/2 - (k+1))

private theorem extend_home (k : Nat) (a : Nat → Bool) (v : Nat) : extend k a (home k v) = a v := by
  have outside : ¬ home k v < floor k := by unfold home; omega
  have read : home k v / 2 - (k+1) = v := by unfold home floor; omega
  simp [extend,outside,read]

theorem pad_pointwise (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home k = a ∧ (pad k f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,eq,h⟩
    have source : (f.relabel (home k)).eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      exact fun r hr => (CNF.eval_eq_true_iff ..).mp h r (List.mem_append_left _ hr)
    rwa [CNF.eval_relabel,eq] at source
  · intro yes
    have equation : extend k a ∘ home k = a := funext (extend_home k a)
    refine ⟨extend k a,equation,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases row_view hr with body | ⟨i,hi,x,hx,b,rfl⟩
    · have sat : (f.relabel (home k)).eval (extend k a) = true := by rwa [CNF.eval_relabel,equation]
      exact (CNF.eval_eq_true_iff ..).mp sat r body
    · obtain ⟨p,q⟩ := hub_small hi
      have on : extend k a (left i) = true := by
        have modZero : left i % 2 = 0 := by unfold left; omega
        simp [extend,p,modZero]
      have off : extend k a (right i) = false := by
        have modOne : right i % 2 = 1 := by unfold right; omega
        simp [extend,q,modOne]
      cases b <;> simp [wire,Clause.eval_cons,Clause.eval_nil,Literal.eval,on,off]

theorem pad_sat (k : Nat) (f : CNF Nat) : (pad k f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b ∘ home k,(pad_pointwise k f _).mp ⟨b,rfl,h⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (pad_pointwise k f a).mpr h
    exact ⟨b,yes⟩

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding
