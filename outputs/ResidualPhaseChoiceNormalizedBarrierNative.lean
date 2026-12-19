import ResidualPhaseChoiceNormalizedBarrierProjection
import ResidualPhaseChoiceExistenceBarrierNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain State Model offer allowed others touches neighbors)
open ExistenceBarrier (binary pivot shift binary_eval binary_width pivot_literal pivot_the_only_names
  activate active_core active_pivot active_keeps PreservesExistence encState)

set_option maxHeartbeats 1500000

def normalized (f : CNF Nat) : Prop := ∀ r ∈ f, r.length ≤ 3 ∧ (r.map Prod.fst).Nodup

theorem formula_normalized (f : CNF Nat) : normalized (formula f) := by
  intro r hr
  rcases List.mem_append.mp hr with inCore | after
  · simp only [binary,List.mem_cons,List.not_mem_nil,or_false] at inCore
    rcases inCore with rfl | rfl | rfl <;> decide
  · rcases List.mem_cons.mp after with rfl | tail
    · decide
    · rcases List.mem_append.mp tail with fromLink | fromBody
      · simp only [links,List.mem_cons,List.not_mem_nil,or_false] at fromLink
        rcases fromLink with rfl | rfl | rfl <;> decide
      · obtain ⟨width,supportSize⟩ := (body_shape f).1 r fromBody
        refine ⟨width.le,List.nodup_iff_length_dedup_eq.mpr ?_⟩
        simpa only [DistinctSupports.support,List.card_toFinset,List.length_map,width] using supportSize

theorem formula_dedup_fixed (f : CNF Nat) : (formula f).map List.dedup = formula f := by
  conv_rhs => rw [← List.map_id (formula f)]
  apply List.map_congr_left
  intro r hr
  exact List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (formula_normalized f r hr).2)

theorem source_core (f : CNF Nat) : BinaryAffine.binaryCore (formula f) = binary :=
  split_core (fun _ hr => rest_width hr)

private theorem width (f : CNF Nat) : ThreeRows (rest f) := fun _ hr => rest_width hr
private theorem scope (f : CNF Nat) : OutsidePivot (rest f) := fun _ hr _ hl => rest_scope hr hl

private def control (i : Fin 3) : Domain := ([(i.val+3,false),(14,true),(16,true)],i.val+1)

private theorem link_domains : links.zipIdx 1 = [control 0,control 1,control 2] := rfl

private theorem control_in_links (i : Fin 3) : control i ∈ links.zipIdx 1 := by
  have slots : i = 0 ∨ i = 1 ∨ i = 2 := by
    have val : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases val with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases slots with rfl | rfl | rfl <;> simp [link_domains]

section
attribute [local irreducible] initial

set_option maxRecDepth 4096 in
private theorem neighbors_of_tail {data : CNF Nat} (wide : ThreeRows (links ++ data))
    (outside : OutsidePivot (links ++ data)) (dataScope : ∀ r ∈ data, ∀ l ∈ r, 6 ≤ l.1) :
    let s := initial (links ++ data)
    neighbors s.2 pivot (others s.1 pivot) = links.zipIdx 1 := by
  let s := initial (links ++ data)
  let seen := touches s.2 pivot
  have p : pivot ∈ s.1 := has_pivot wide outside
  have split : others s.1 pivot = links.zipIdx 1 ++ data.zipIdx 4 := by
    change others (initial (links ++ data)).1 pivot = _
    rw [kept wide outside,List.zipIdx_append]
    rfl
  have inSource {d : Domain} (hd : d ∈ links.zipIdx 1 ++ data.zipIdx 4) : d ∈ s.1 := by
    rw [← split] at hd
    exact (List.mem_filter.mp hd).1
  have on (i : Fin 3) : seen (control i) = true := by
    have mem := inSource (List.mem_append_left _ (control_in_links i))
    have used : (i.val+3,false) ∈ (control i).1 := List.mem_cons_self
    have blocked : allowed s.2 (offer pivot (i.val,true)) (offer (control i) (i.val+3,false)) = false := by
      apply Bool.eq_false_iff.mpr
      intro edge
      obtain ⟨a,core,h1,h2⟩ := (initial_relation wide outside p mem (pivot_literal i) used).mp edge
      exact Bool.false_ne_true (h2.symm.trans ((binary_eval a).mp core i h1))
    exact List.any_eq_true.mpr ⟨(i.val,true),pivot_literal i,List.any_eq_true.mpr
      ⟨(i.val+3,false),used,by simp [blocked]⟩⟩
  have off (d : Domain) (hd : d ∈ data.zipIdx 4) : seen d = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨z,hz,star⟩ := List.any_eq_true.mp bad
    obtain ⟨l,hl,no⟩ := List.any_eq_true.mp star
    obtain ⟨i,rfl⟩ := pivot_the_only_names hz
    have high := dataScope d.1 (List.fst_mem_of_mem_zipIdx hd) l hl
    let base : Nat → Bool := fun _ => l.2
    let a := activate base i
    have value : a l.1 = l.2 :=
      active_keeps (a := base) (i := i) (n := l.1) (by omega) (by omega)
    have present := inSource (List.mem_append_right _ hd)
    have allow : allowed s.2 (offer pivot (i.val,true)) (offer d l) = true :=
      (initial_relation wide outside p present (pivot_literal i) hl).mpr
        ⟨a,active_core base i,active_pivot base i,value⟩
    have denied : (!allowed s.2 (offer pivot (i.val,true)) (offer d l)) = true := no
    simpa [allow] using denied
  have noBody : (data.zipIdx 4).filter seen = [] := List.filter_eq_nil_iff.mpr (by
    intro r hr yes
    exact Bool.false_ne_true ((off r hr).symm.trans yes))
  change (others s.1 pivot).filter seen = links.zipIdx 1
  rw [split,List.filter_append,noBody,List.append_nil]
  apply List.filter_eq_self.mpr
  intro d hd
  rw [link_domains] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact on 0
  · exact on 1
  · exact on 2

end

theorem fixed_neighbors (f : CNF Nat) :
    neighbors (source f).2 pivot (others (source f).1 pivot) = links.zipIdx 1 :=
  neighbors_of_tail (width f) (scope f) (fun _ hr _ hl => body_scope hr hl)

private abbrev R := BatchBinary.encRow
private abbrev C := encList R

private theorem coupled_poly : ComputableInPolyTime coupled C C :=
  listAppend' AffinePeriodHardness.query_polynomial (const [[(0,false),(1,true)]])

private theorem body_poly : ComputableInPolyTime body C C := by
  have shift_poly : ComputableInPolyTime shift encNat encNat := by unfold shift; fun_prop
  exact (CNF.computableInPolyTime_relabel shift_poly).comp (SupportBlindReduction.native_poly.comp coupled_poly)

theorem formula_poly : ComputableInPolyTime formula encCNF encCNF := by
  let front : CNF Nat := binary ++ [pivot.1] ++ links
  have representation (f : CNF Nat) : formula f = front ++ body f := by
    simp [front,formula,packet,rest,List.append_assoc]
  exact (listAppend' (const front) body_poly).of_enc_eq (fun f => congrArg C (representation f))

private theorem inputs_poly :
    ComputableInPolyTime (fun f : CNF Nat => ((BinaryAffine.setup f).2,ChoicePath.remaining f))
      C (encPair C C) := BinaryAffine.setup_poly.snd'.prod ChoicePath.remaining_poly

private theorem read_poly : ComputableInPolyTime ExistenceBarrier.initial C encState :=
  ChoicePair.start_poly.comp inputs_poly

theorem initial_formula (f : CNF Nat) : ExistenceBarrier.initial (formula f) = source f := rfl

section
attribute [local irreducible] ExistenceBarrier.initial formula

theorem source_poly : ComputableInPolyTime source encCNF encState :=
  (read_poly.comp formula_poly).of_enc_eq (fun f => congrArg encState (initial_formula f).symm)

end

def Promise (g : CNF Nat) : Prop :=
  normalized g ∧ BinaryAffine.binaryCore g = binary ∧
  pivot ∈ (ExistenceBarrier.initial g).1 ∧
  (others (ExistenceBarrier.initial g).1 pivot |> neighbors (ExistenceBarrier.initial g).2 pivot).length = 3 ∧
  Model (project (ExistenceBarrier.initial g) pivot)

theorem formula_promised (f : CNF Nat) : Promise (formula f) := by
  refine ⟨formula_normalized f,source_core f,?_,?_,?_⟩
  · rw [initial_formula]
    exact has_pivot (width f) (scope f)
  · rw [initial_formula,fixed_neighbors,link_domains]
    rfl
  · rw [initial_formula]
    exact projected_always_sat f

def SafeNormalized : Set (CNF Nat) := {g | Promise g ∧ PreservesExistence (ExistenceBarrier.initial g)}

theorem normalized_safety_np_hard : NPHard encCNF SafeNormalized := by
  have reduction : PolyTimeReducible encCNF encCNF SAT SafeNormalized := by
    refine ⟨formula,formula_poly,fun f => ?_⟩
    change f ∈ SAT ↔ Promise (formula f) ∧ PreservesExistence (ExistenceBarrier.initial (formula f))
    rw [initial_formula,and_iff_right (formula_promised f)]
    exact mem_SAT.trans (preserves_iff_sat f).symm
  exact CookLevin.SAT_npComplete.2.trans reduction

theorem P_eq_NP_of_normalized_checker (check : CNF Nat → Bool)
    (native : ComputableInPolyTime check encCNF encBool)
    (correct : ∀ g, Promise g → (check g = true ↔ PreservesExistence (ExistenceBarrier.initial g)))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  apply mem_P.mpr
  refine ⟨fun f => check (formula f),native.comp formula_poly,fun f => mem_SAT.trans ?_⟩
  have good := correct _ (formula_promised f)
  rw [initial_formula] at good
  exact (good.trans (preserves_iff_sat f)).symm

end CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.formula_dedup_fixed
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.fixed_neighbors
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.normalized_safety_np_hard
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.P_eq_NP_of_normalized_checker
