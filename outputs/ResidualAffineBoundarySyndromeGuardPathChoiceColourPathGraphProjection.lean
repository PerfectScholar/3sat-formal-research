import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathGraphRaw

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color forbid outside_data outside_used)
open ColourApexFold (Graph Proper Edge adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open Cofactor (Assignment)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

private abbrev colourKey := PairCompatibility.ObservedColour.key

def Sole (a : Assignment) (v : Nat) (hue : Color) : Prop :=
  a (colourKey v hue) = true ∧ ∀ c : Color,a (colourKey v c) = true → c = hue

def Designated (bs : Bank) (source model : Assignment) : Prop :=
  (∀ c : Color,Sole model (pole c.val) c) ∧
  ∀ x ∈ railNames bs,Sole model (rail x true) (shade (source x))

def release (paint : Nat → Color) (x : Nat) : Bool :=
  decide (paint (x/3) = (⟨x%3,by omega⟩ : Color))

private theorem release_at (paint : Nat → Color) (v : Nat) (c : Color) :
    release paint (colourKey v c) = true ↔ paint v = c := by
  have fit := c.isLt
  have div : colourKey v c / 3 = v := by unfold colourKey PairCompatibility.ObservedColour.key; omega
  have mod : colourKey v c % 3 = c.val := by unfold colourKey PairCompatibility.ObservedColour.key; omega
  simp only [release,div,decide_eq_true_eq]
  rw [show (⟨colourKey v c % 3,by omega⟩ : Color) = c from Fin.ext mod]

private theorem row_sees (a : Assignment) (v : Nat) :
    (row v).eval a = true ↔ ∃ c : Color,a (colourKey v c) = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hit,value⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hit
    exact ⟨c,value⟩
  · rintro ⟨c,value⟩
    exact ⟨lit v c,List.mem_map_of_mem (List.mem_finRange c),value⟩

private theorem forbid_sees (a : Assignment) (e : Edge) (c : Color) :
    (forbid e c).eval a = true ↔ a (colourKey e.1 c) = false ∨ a (colourKey e.2 c) = false := by
  simp [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem release_raw {g : Graph} (scopedGraph : Scoped g) {paint : Nat → Color} (proper : Proper g paint) :
    (raw g).eval (release paint) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  rcases List.mem_append.mp used with narrow | wide
  · obtain ⟨⟨u,v⟩,edge,hue,rfl⟩ := outside_data narrow
    apply (forbid_sees (release paint) (u,v) hue).mpr
    by_cases left : release paint (colourKey u hue) = true
    · right
      apply Bool.eq_false_iff.mpr
      intro right
      have fits := scopedGraph (u,v) edge
      exact proper u fits.1 v fits.2 (adjacent_iff.mpr (Or.inl edge))
        (((release_at paint u hue).mp left).trans ((release_at paint v hue).mp right).symm)
    · exact Or.inl (Bool.eq_false_iff.mpr left)
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp wide
    exact (row_sees (release paint) v).mpr ⟨paint v,(release_at paint v (paint v)).mpr rfl⟩

theorem read_raw {g : Graph} {a : Assignment} (sat : (raw g).eval a = true) :
    ∃ paint : Nat → Color,Proper g paint ∧ ∀ v ∈ g.1,a (colourKey v (paint v)) = true := by
  classical
  have offered (v : Nat) (hv : v ∈ g.1) : ∃ c : Color,a (colourKey v c) = true := by
    have listed : row v ∈ raw g := List.mem_append_right _
      (List.mem_map_of_mem (List.mem_dedup.mpr hv))
    exact (row_sees a v).mp ((CNF.eval_eq_true_iff ..).mp sat _ listed)
  let paint (v : Nat) : Color := if h : v ∈ g.1 then Classical.choose (offered v h) else 0
  have selects (v : Nat) (hv : v ∈ g.1) : a (colourKey v (paint v)) = true := by
    simpa [paint,hv] using Classical.choose_spec (offered v hv)
  refine ⟨paint,?_,selects⟩
  intro u hu v hv nearby same
  have denies (e : Edge) (edge : e ∈ g.2) (hue : Color) :
      a (colourKey e.1 hue) = false ∨ a (colourKey e.2 hue) = false := by
    have listed : forbid e hue ∈ raw g := List.mem_append_left _ (outside_used edge hue)
    exact (forbid_sees a e hue).mp ((CNF.eval_eq_true_iff ..).mp sat _ listed)
  have paintU := selects u hu
  have paintV : a (colourKey v (paint u)) = true := same.symm ▸ selects v hv
  have conflict : a (colourKey u (paint u)) = false ∨ a (colourKey v (paint u)) = false :=
    (adjacent_iff.mp nearby).elim (fun h => denies (u,v) h (paint u))
      (fun h => (denies (v,u) h (paint u)).symm)
  exact conflict.elim (fun off => Bool.noConfusion (off.symm.trans paintU))
    (fun off => Bool.noConfusion (off.symm.trans paintV))

theorem raw_pointwise (bs : Bank) (a : Assignment) :
    (∃ model : Assignment,(rawBank bs).eval model = true ∧ Designated bs a model) ↔ Holds ([],bs) a := by
  constructor
  · rintro ⟨model,sat,poles,chosenRails⟩
    obtain ⟨paint,proper,chooses⟩ := read_raw (g := hardGraph bs) sat
    exact (hard_pointwise bs a).mp ⟨paint,proper,
      fun c => (poles c).2 _ (chooses _ (old_names (pole_live bs c))),
      fun x hx => (chosenRails x hx).2 _ (chooses _ (old_names (rail_live hx true)))⟩
  · intro works
    obtain ⟨paint,proper,poles,wires⟩ := (hard_pointwise bs a).mpr works
    have scopedGraph : Scoped (hardGraph bs) :=
      ColourApexFold.DegreeAttachment.attach_scope (ColourApexFold.LargeGirthPadding.pad_scoped (scope bs))
    have sole (v : Nat) (c : Color) (same : paint v = c) : Sole (release paint) v c :=
      ⟨(release_at paint v c).mpr same,fun d live => ((release_at paint v d).mp live).symm.trans same⟩
    exact ⟨release paint,release_raw scopedGraph proper,fun c => sole _ _ (poles c),
      fun x hx => sole _ _ (wires x hx)⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization
