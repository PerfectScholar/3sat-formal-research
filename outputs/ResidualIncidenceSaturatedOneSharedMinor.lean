import ResidualIncidenceSaturatedOneSharedBarrier
import ResidualHornPairLinearBarrier
import AffineConditionalSyndromeSharedChoice

namespace CanonicalResidual.WideAuxiliary.JointBoundary.OneShared

open Cslib.Logic.PL

set_option maxHeartbeats 850000
set_option maxRecDepth 11000

private theorem extends_restrict {f : CNF Nat} {aux : Finset Nat} {x : Nat} (outside : x ∉ aux)
    (bit : Bool) (a : Nat → Bool) :
    ExtendsBy (f.restrict x bit) aux a ↔ ExtendsBy f aux (Function.update a x bit) := by
  constructor
  · rintro ⟨b,agrees,model⟩
    refine ⟨Function.update b x bit,fun v hv => ?_,by rwa [CNF.eval_restrict] at model⟩
    by_cases same : v = x
    · subst v
      simp
    · simp [Function.update_of_ne same,agrees v hv]
  · rintro ⟨b,agrees,model⟩
    refine ⟨Function.update b x (a x),fun v hv => ?_,?_⟩
    · by_cases same : v = x
      · subst v
        simp
      · simpa [Function.update_of_ne same] using agrees v hv
    · have fixed : b x = bit := by simpa using agrees x outside
      have same : Function.update (Function.update b x (a x)) x bit = b := by
        funext v
        by_cases hit : v = x
        · subst v
          simp [fixed]
        · simp [Function.update_of_ne hit]
      rwa [CNF.eval_restrict,same]

theorem extends_restrict_list {f : CNF Nat} {aux : Finset Nat} (pins : Clause Nat)
    (outside : ∀ l ∈ pins,l.1 ∉ aux) (a : Nat → Bool) :
    ExtendsBy (f.restrictList pins) aux a ↔ ExtendsBy f aux (CNF.applyAssignList pins a) := by
  induction pins generalizing f with
  | nil => rfl
  | cons l tail ih =>
    rw [CNF.restrictList_cons,CNF.applyAssignList_cons,
      ih (fun l used => outside l (List.mem_cons_of_mem _ used))]
    exact extends_restrict (outside l List.mem_cons_self) l.2 _

theorem restriction_lower {p : Pair} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ f,r.length ≤ 3) (pins : Clause Nat) (outside : ∀ l ∈ pins,l.1 ∉ aux)
    (meaning : ∀ a : Nat → Bool,
      ExtendsBy f aux (CNF.applyAssignList pins a) ↔ Target p a) :
    2 ≤ aux.card := by
  apply needs_two shape (f := f.restrictList pins)
  · intro a
    exact (extends_restrict_list pins outside a).trans (meaning a)
  · intro r used
    obtain ⟨s,hs,rfl⟩ := HornPair.restrictList_view used
    exact (List.length_filter_le ..).trans (width s hs)

theorem source_minor_requires_two {p : Pair} (shape : Shape p) {original g : CNF Nat}
    {x y : Nat} {aux : Finset Nat} (different : x ≠ y) (fx : Fresh p x) (fy : Fresh p y)
    (width : ∀ r ∈ g,r.length ≤ 3) (pins : Clause Nat)
    (newOutside : ∀ l ∈ pins,l.1 ∉ aux) (oldOutside : ∀ l ∈ pins,l.1 ∉ ({x,y} : Finset Nat))
    (recover : original.restrictList pins = source p x y)
    (repr : ∀ a : Nat → Bool,ExtendsBy g aux a ↔ ExtendsBy original {x,y} a) :
    2 ≤ aux.card := by
  apply restriction_lower shape width pins newOutside
  intro a
  rw [repr,← extends_restrict_list pins oldOutside a,recover]
  exact source_exact different fx fy a

open IncidenceSaturated in
theorem direct_declines_from_minor {p : Pair} (shape : Shape p) {d : Input}
    (width : ∀ r ∈ d.1,r.length ≤ 3) (different : d.2.1 ≠ d.2.2)
    (fx : Fresh p d.2.1) (fy : Fresh p d.2.2) (pins : Clause Nat)
    (oldOutside : ∀ l ∈ pins,l.1 ∉ ({d.2.1,d.2.2} : Finset Nat))
    (recover : d.1.restrictList pins = source p d.2.1 d.2.2) :
    BinaryBranches.Direct.compile d = none := by
  cases hit : BinaryBranches.Direct.compile d with
  | none => rfl
  | some g =>
    have repr (a : Nat → Bool) : ExtendsBy g ∅ a ↔ ExtendsBy d.1 {d.2.1,d.2.2} a := by
      rw [eval_of_empty_extends,BinaryBranches.Direct.compile_exact hit a]
      simp [ExtendsBy,pairNames]
    have no := source_minor_requires_two shape different fx fy
      (BinaryBranches.Direct.compile_width hit width) pins (by simp) oldOutside recover repr
    simp at no

namespace Controls

def boundary (rightHot : Bool) : Pair :=
  ⟨{3,4,5},{6,7,8},2,true,rightHot,fun _ => true⟩

def original (rightHot : Bool) : CNF Nat :=
  source (boundary rightHot) 0 1 ++ [[(0,false),(9,true),(10,false)],[(1,true),(11,false),(12,true)]]

def pins : Clause Nat := [(9,true),(12,true)]

theorem boundary_shape (rightHot : Bool) : Shape (boundary rightHot) := by
  cases rightHot <;> unfold Shape boundary <;> decide +kernel

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f ++ g : CNF Nat).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

theorem minor_replays (rightHot : Bool) :
    (original rightHot).restrictList pins = source (boundary rightHot) 0 1 := by
  have h9 : 9 ∉ (source (boundary rightHot) 0 1).vars := by
    intro used
    have h := source_contains used
    simp [boundary] at h
  have h12 : 12 ∉ (source (boundary rightHot) 0 1).vars := by
    intro used
    have h := source_contains used
    simp [boundary] at h
  simp only [original,pins,CNF.restrictList_cons,CNF.restrictList_nil,restrict_append,
    CNF.restrict_eq_self_of_notMem_vars h9,CNF.restrict_eq_self_of_notMem_vars h12]
  simp [CNF.restrict]

theorem original_width (rightHot : Bool) : ∀ r ∈ original rightHot,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with first | last
  · exact source_width (boundary_shape rightHot) 0 1 r first
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl | rfl <;> decide

theorem original_direct_declines (rightHot : Bool) :
    IncidenceSaturated.BinaryBranches.Direct.compile (original rightHot,0,1) = none := by
  refine direct_declines_from_minor (p := boundary rightHot) (boundary_shape rightHot)
    (original_width rightHot) (by change 0 ≠ 1; decide) ?_ ?_ pins ?_ (minor_replays rightHot)
  · cases rightHot <;> unfold Fresh boundary <;> decide
  · cases rightHot <;> unfold Fresh boundary <;> decide
  · change ∀ l ∈ pins,l.1 ∉ ({0,1} : Finset Nat)
    decide

open BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice

def alignedBlocks (left : Bool) : Finset Nat :=
  if left then {2,3,4,5} else {2,3,6,7}

def alignedTarget (a : Nat → Bool) : Prop := Holds alignedBlocks (fun _ => true) a

private def commonHead : Clause Nat := [(2,true),(3,true)]
private def separateTails : CNF Nat := [[(4,true),(5,true)],[(6,true),(7,true)]]

private theorem aligned_meaning (a : Nat → Bool) :
    (independent (common commonHead separateTails)).eval a = true ↔ alignedTarget a := by
  simp only [independent,common,commonHead,separateTails,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    Bool.or_false,Bool.and_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨left,right⟩ side
    cases side
    · simpa [alignedBlocks,or_assoc] using right
    · simpa [alignedBlocks,or_assoc] using left
  · intro sides
    exact ⟨by simpa [alignedBlocks,or_assoc] using sides true,
      by simpa [alignedBlocks,or_assoc] using sides false⟩

theorem aligned_pair_one_suffices :
    ∃ g : CNF Nat,g.length = 3 ∧ (∀ r ∈ g,r.length ≤ 3) ∧ RepresentsRelation g {0} alignedTarget := by
  refine ⟨commonEncode 0 commonHead separateTails,by decide,commonEncode_width (by decide) (by decide),?_⟩
  intro a
  exact (commonEncode_exact _ _ _ (by decide) (by decide) a).trans (aligned_meaning a)

theorem aligned_pair_zero_impossible {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ¬ RepresentsRelation f ∅ alignedTarget := by
  intro exactRep
  let phase : Phase (∅ : Finset Nat) := fun _ => false
  let sample (i : Nat) (v : Nat) : Bool := (v == i) || (v == 6)
  have inPhase (i : Nat) (yes : alignedTarget (sample i)) : InPhase f ∅ phase (sample i) :=
    ⟨by simp,(eval_of_empty_extends f _).mp ((exactRep _).mpr yes)⟩
  have close := phase_majority (I := Bool) (blocks := alignedBlocks) (sign := fun _ => true)
    exactRep (by intro b; cases b <;> decide) width phase
  let m (v : Nat) := BoundaryStates.majority (sample 2 v) (sample 3 v) (sample 4 v)
  have h2 : alignedTarget (sample 2) := (aligned_meaning _).mp (by decide +kernel)
  have h3 : alignedTarget (sample 3) := (aligned_meaning _).mp (by decide +kernel)
  have h4 : alignedTarget (sample 4) := (aligned_meaning _).mp (by decide +kernel)
  have yes := (exactRep m).mp ⟨m,fun _ _ => rfl,(close _ _ _ (inPhase _ h2) (inPhase _ h3) (inPhase _ h4)).2⟩
  have no : ¬ alignedTarget m := fun yes =>
    (show (independent (common commonHead separateTails)).eval m ≠ true by decide +kernel)
      ((aligned_meaning _).mpr yes)
  exact no yes

end Controls

end CanonicalResidual.WideAuxiliary.JointBoundary.OneShared
