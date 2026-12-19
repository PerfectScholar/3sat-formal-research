import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotient
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBasisCoversGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Board

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open SignedPropagationSubstitution (signedValue)
open CommonQuotient (lookup)

set_option maxHeartbeats 900000

def normalized (s : State) : CNF Nat := contract (buildPlan s) s.1

theorem normalized_eval (s : State) (a : Nat → Bool) :
    (normalized s).eval a = s.1.eval (SignedPropagationSubstitution.restore (substitution s) a) := by
  rw [normalized,contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval]
  rfl

theorem normalized_width {s : State} (width : Width s) : BinaryBasis.Binary (normalized s) := by
  intro r used
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp used
  obtain ⟨old,inside,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact (List.dedup_sublist _).length_le.trans (by simpa using width old inside)

theorem original_model {s : State} (width : Width s) {a : Nat → Bool}
    (yes : s.1.eval a = true) : (normalized s).eval a = true := by
  rw [normalized_eval]
  exact (CNF.eval_congr fun v h => (board_restores width yes (List.mem_dedup.mpr
    (List.mem_append_left _ (CNF.mem_distinctVars.mpr h)))).symm).trans yes

theorem normalized_name {s : State} (width : Width s) {v : Nat} (named : v ∈ (normalized s).vars) :
    v ∈ Projected.keys s ∧ substitution s v = (v,false) := by
  obtain ⟨r,used,b,h⟩ := CNF.mem_vars.mp named
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  have real : (v,b) ∈ c := List.mem_dedup.mp h
  obtain ⟨old,listed,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  obtain ⟨l,seen,mapped⟩ := List.mem_map.mp real
  have hv : (substitution s l.1).1 = v := congrArg Prod.fst mapped
  have key : l.1 ∈ Projected.keys s := List.mem_dedup.mpr (List.mem_append_left _
    (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨old,listed,l.2,seen⟩)))
  have facts := (substitution_spec width key).1
  have fix := representative_fixed width key
  rw [hv] at facts fix
  exact ⟨facts,fix⟩

theorem normalized_free {s : State} (width : Width s) (free : BasisCovers.Free s.1) :
    BasisCovers.Free (normalized s) := by
  intro l
  obtain ⟨a,model,value⟩ := free l
  exact ⟨a,original_model width model,value⟩

private theorem start_name {f : CNF Nat} {l r : Std.Sat.Literal Nat} (different : l ≠ r)
    (p : GuardImplicationTable.Path f l r) : l.1 ∈ f.vars := by
  rcases p.cases_head with eq | ⟨m,edge,_⟩
  · exact (different eq).elim
  · obtain ⟨c,listed,literal,_,_⟩ := edge
    exact CNF.mem_vars.mpr ⟨c,listed,l.negate.2,literal⟩

theorem normalized_antisymmetric {s : State} (width : Width s) (free : BasisCovers.Free s.1) :
    BasisCovers.Antisymmetric (normalized s) := by
  intro l r forward backward
  by_contra diff
  have narrow := normalized_width width
  have live := normalized_free width free
  obtain ⟨keyL,fixL⟩ := normalized_name width
    (start_name diff ((BasisCovers.precedes_eq_path narrow live l r).mp forward))
  obtain ⟨keyR,fixR⟩ := normalized_name width
    (start_name (fun e => diff e.symm) ((BasisCovers.precedes_eq_path narrow live r l).mp backward))
  have tied : Related s.1 l.1 r.1 := by
    refine ⟨l.2 != r.2,fun a valid => ?_⟩
    have ok := original_model width valid
    have eq : Literal.eval a l = Literal.eval a r :=
      Bool.eq_iff_iff.mpr ⟨forward a ok,backward a ok⟩
    cases p : l.2 <;> cases q : r.2 <;>
      cases al : a l.1 <;> cases ar : a r.1 <;> simp_all [Literal.eval,signedValue]
  have named := (class_exact width keyL keyR).mpr tied
  rw [fixL,fixR] at named
  change l.1 = r.1 at named
  obtain ⟨a,old,left⟩ := free l
  have right : a r.1 = r.2 := beq_iff_eq.mp
    (forward a (original_model width old) (beq_iff_eq.mpr left))
  exact diff (Prod.ext named (left.symm.trans ((congrArg a named).trans right)))

theorem equivalent_substitutions {s t : State} (widthS : Width s) (widthT : Width t)
    (models : ∀ a,s.1.eval a = true ↔ t.1.eval a = true)
    (keys : ∀ x,x ∈ Projected.keys s ↔ x ∈ Projected.keys t)
    {x : Nat} (named : x ∈ Projected.keys s) : substitution s x = substitution t x := by
  have namedT := (keys x).mp named
  have matchFor (y : Nat) (b : Bool) : Matches s.1 x y b ↔ Matches t.1 x y b :=
    ⟨fun h a p => h a ((models a).mpr p),fun h a p => h a ((models a).mp p)⟩
  obtain ⟨keyS,signS,minS⟩ := substitution_spec widthS named
  obtain ⟨keyT,signT,minT⟩ := substitution_spec widthT namedT
  have rep : (substitution s x).1 = (substitution t x).1 := Nat.le_antisymm
    (minS _ ((keys _).mpr keyT) ⟨_,(matchFor ..).mpr signT⟩)
    (minT _ ((keys _).mp keyS) ⟨_,(matchFor ..).mp signS⟩)
  rw [substitution_lookup named,substitution_lookup namedT] at rep ⊢
  let y := least (GuardImplicationTable.build t.1) (Projected.keys t) x
  change least (GuardImplicationTable.build s.1) (Projected.keys s) x = y at rep
  have tests : test (GuardImplicationTable.build s.1) x y false =
      test (GuardImplicationTable.build t.1) x y false :=
    Bool.eq_iff_iff.mpr ((test_exact widthS x y false).trans
      ((matchFor y false).trans (test_exact widthT x y false).symm))
  simp only [choose,rep,tests]
  rfl

theorem normalized_equivalent {s t : State} (widthS : Width s) (widthT : Width t)
    (models : ∀ a,s.1.eval a = true ↔ t.1.eval a = true)
    (keys : ∀ x,x ∈ Projected.keys s ↔ x ∈ Projected.keys t) (a : Nat → Bool) :
    (normalized s).eval a = true ↔ (normalized t).eval a = true := by
  rw [normalized_eval,normalized_eval]
  have same : s.1.eval (SignedPropagationSubstitution.restore (substitution s) a) =
      s.1.eval (SignedPropagationSubstitution.restore (substitution t) a) := by
    apply CNF.eval_congr
    intro x used
    have active : x ∈ Projected.keys s := List.mem_dedup.mpr
      (List.mem_append_left _ (CNF.mem_distinctVars.mpr used))
    simp only [SignedPropagationSubstitution.restore,equivalent_substitutions widthS widthT models keys active]
  rw [same]
  exact models _

theorem same_normalized_cross_links {s t : State} (widthS : Width s) (widthT : Width t)
    (free : BasisCovers.Free s.1) (models : ∀ a,s.1.eval a = true ↔ t.1.eval a = true)
    (keys : ∀ x,x ∈ Projected.keys s ↔ x ∈ Projected.keys t)
    (body : SignedSharing.Form) {x y : Nat} (apart : x ≠ y) :
    (x,y,y) ∈ MixedRegion.geometry (BinaryBasis.reduce (normalized s),body) ↔
      (x,y,y) ∈ MixedRegion.geometry (BinaryBasis.reduce (normalized t),body) :=
  BasisCovers.equivalent_bases_same_cross_links (normalized_width widthS) (normalized_width widthT)
    (normalized_free widthS free) (normalized_antisymmetric widthS free)
    (normalized_equivalent widthS widthT models keys) body apart

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Board
