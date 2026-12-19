import ResidualPhaseChoiceExistenceBarrierProjection
import ResidualPhaseChoicePairNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain State Model offer allowed others touches neighbors)

set_option maxHeartbeats 1300000

private def control (i : Fin 3) : Domain :=
  ([(i.val+3,false),(7,true),(7,true)],i.val+1)

private theorem link_domains : links.zipIdx 1 = [control 0,control 1,control 2] := rfl

private theorem control_in_links (i : Fin 3) : control i ∈ links.zipIdx 1 := by
  have slots : i = 0 ∨ i = 1 ∨ i = 2 := by
    have val : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases val with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases slots with rfl | rfl | rfl <;> simp [link_domains]

theorem fixed_neighbors (f : CNF Nat) :
    neighbors (source f).2 pivot (others (source f).1 pivot) = links.zipIdx 1 := by
  let seen := touches (source f).2 pivot
  have split : others (source f).1 pivot = links.zipIdx 1 ++ (body f).zipIdx 4 := by
    rw [source_others,rest,List.zipIdx_append] <;> rfl
  have inSource {d : Domain} (hd : d ∈ links.zipIdx 1 ++ (body f).zipIdx 4) : d ∈ (source f).1 := by
    rw [← split] at hd
    exact (List.mem_filter.mp hd).1
  have on (i : Fin 3) : seen (control i) = true := by
    have mem := inSource (List.mem_append_left _ (control_in_links i))
    have used : (i.val+3,false) ∈ (control i).1 := List.mem_cons_self
    have blocked : allowed (source f).2 (offer pivot (i.val,true)) (offer (control i) (i.val+3,false)) = false := by
      apply Bool.eq_false_iff.mpr
      intro edge
      obtain ⟨a,core,h1,h2⟩ := (source_relation (pivot_mem f) mem (pivot_literal i) used).mp edge
      exact Bool.false_ne_true (h2.symm.trans ((binary_eval a).mp core i h1))
    exact List.any_eq_true.mpr ⟨(i.val,true),pivot_literal i,List.any_eq_true.mpr
      ⟨(i.val+3,false),used,by simp [blocked]⟩⟩
  have off (d : Domain) (hd : d ∈ (body f).zipIdx 4) : seen d = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨z,hz,star⟩ := List.any_eq_true.mp bad
    obtain ⟨l,hl,no⟩ := List.any_eq_true.mp star
    obtain ⟨i,rfl⟩ := pivot_the_only_names hz
    have high := body_scope (List.fst_mem_of_mem_zipIdx hd) hl
    let base : Nat → Bool := fun _ => l.2
    let a := activate base i
    have value : a l.1 = l.2 :=
      active_keeps (a := base) (i := i) (n := l.1) (by omega) (by omega)
    have present := inSource (List.mem_append_right _ hd)
    have allow := (source_relation (pivot_mem f) present (pivot_literal i) hl).mpr
      ⟨a,active_core base i,active_pivot base i,value⟩
    simp [allow] at no
  have noBody : ((body f).zipIdx 4).filter seen = [] := List.filter_eq_nil_iff.mpr (by
    intro r hr yes
    exact Bool.false_ne_true ((off r hr).symm.trans yes))
  change (others (source f).1 pivot).filter seen = links.zipIdx 1
  rw [split,List.filter_append,noBody,List.append_nil]
  apply List.filter_eq_self.mpr
  intro d hd
  rw [link_domains] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact on 0
  · exact on 1
  · exact on 2

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev V := encPair encUnary L
abbrev encState : State ↪ List Bool := encPair (encList D) (encList (encPair V V))

private theorem pad_poly : ComputableInPolyTime pad R R := by
  have head := headD (encA := L) (encL := R) ((0,false) : BinaryAffine.Lit)
  have one := cons' head id'
  have two := cons' head one
  let size := length_list L
  have run := (beq size (const 1)).ite two ((beq size (const 2)).ite one id')
  exact run.of_enc_eq (fun r => by simp [pad,beq_iff_eq])

private theorem body_poly : ComputableInPolyTime body C C := by
  have shift_poly : ComputableInPolyTime shift encNat encNat := by
    unfold shift
    fun_prop
  have renamed := CNF.computableInPolyTime_relabel shift_poly
  exact (map pad_poly).comp (renamed.comp AffinePeriodHardness.query_polynomial)

theorem formula_poly : ComputableInPolyTime formula encCNF encCNF := by
  let front : CNF Nat := binary ++ [pivot.1] ++ links
  have representation (f : CNF Nat) : formula f = front ++ body f := by
    simp [front,formula,rows,rest,List.append_assoc]
  exact (listAppend' (const front) body_poly).of_enc_eq (fun f => congrArg C (representation f))

def initial (f : CNF Nat) : State :=
  ChoicePair.start (BinaryAffine.setup f).2 (ChoicePath.remaining f)

private theorem inputs_poly :
    ComputableInPolyTime (fun f : CNF Nat => ((BinaryAffine.setup f).2,ChoicePath.remaining f))
      C (encPair C C) := BinaryAffine.setup_poly.snd'.prod ChoicePath.remaining_poly

private theorem initial_poly : ComputableInPolyTime initial C encState :=
  ChoicePair.start_poly.comp inputs_poly

private theorem initial_formula (f : CNF Nat) : initial (formula f) = source f := rfl

attribute [local irreducible] initial formula

theorem source_poly : ComputableInPolyTime source encCNF encState :=
  (initial_poly.comp formula_poly).of_enc_eq (fun f => congrArg encState (initial_formula f).symm)

def SafeStates : Set State := {s | PreservesExistence s}
def SafeFormulas : Set (CNF Nat) := {f | PreservesExistence (initial f)}

theorem exact_safety_np_hard : NPHard encState SafeStates := by
  have reduction : PolyTimeReducible encCNF encState SAT SafeStates :=
    ⟨source,source_poly,fun f => mem_SAT.trans (preserves_iff_sat f).symm⟩
  exact CookLevin.SAT_npComplete.2.trans reduction

theorem initial_safety_np_hard : NPHard encCNF SafeFormulas := by
  have reduction : PolyTimeReducible encCNF encCNF SAT SafeFormulas :=
    ⟨formula,formula_poly,fun f => by
      change f ∈ SAT ↔ PreservesExistence (initial (formula f))
      rw [initial_formula]
      exact mem_SAT.trans (preserves_iff_sat f).symm⟩
  exact CookLevin.SAT_npComplete.2.trans reduction

def Promise (s : State) : Prop :=
  ChoicePair.Unique s ∧ pivot ∈ s.1 ∧
  (∀ d ∈ s.1, d.1.length = 3) ∧
  neighbors s.2 pivot (others s.1 pivot) = links.zipIdx 1 ∧
  Model (project s pivot)

theorem source_promised (f : CNF Nat) : Promise (source f) :=
  ⟨source_unique f,pivot_mem f,source_width f,fixed_neighbors f,projected_always_sat f⟩

theorem P_eq_NP_of_exact_checker (check : State → Bool)
    (native : ComputableInPolyTime check encState encBool)
    (correct : ∀ s, Promise s → (check s = true ↔ PreservesExistence s))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  apply mem_P.mpr
  exact ⟨fun f => check (source f),native.comp source_poly,fun f =>
    mem_SAT.trans ((correct (source f) (source_promised f)).trans (preserves_iff_sat f)).symm⟩

theorem same_projection_answer_opposite_safety :
    Model (project (source []) pivot) ∧ Model (project (source [[]]) pivot) ∧
    PreservesExistence (source []) ∧ ¬ PreservesExistence (source [[]]) := by
  refine ⟨projected_always_sat [],projected_always_sat [[]],(preserves_iff_sat []).mpr ⟨fun _ => false,rfl⟩,?_⟩
  intro fail
  obtain ⟨a,h⟩ := (preserves_iff_sat [[]]).mp fail
  simp at h

end CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier.fixed_neighbors
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier.exact_safety_np_hard
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier.initial_safety_np_hard
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier.P_eq_NP_of_exact_checker
