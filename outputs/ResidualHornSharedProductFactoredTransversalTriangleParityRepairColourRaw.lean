import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.Neighbourhood
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
  (Color key scope scope_mem scope_disjoint in_scope exterior forbid outside_used)

set_option maxRecDepth 17000
set_option maxHeartbeats 2500000

private def gateBank (vs : List Nat) : CNF Nat :=
  vs.flatMap fun v => AffineCertificate.rows (colourGate v)

def repeatedColourEquations (vs : List Nat) : Equations :=
  vs.flatMap fun v => List.replicate 4 (colourEquation v)

private theorem gate_rows_present {g : ColourGraph} {v : Nat} (hv : v ∈ g.1.dedup) :
    AffineCertificate.rows (colourGate v) ⊆ rawColourQuery g :=
  fun _ hr => List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,hr⟩)

private theorem gate_rows_eligible {g : ColourGraph} {v : Nat} (hv : v ∈ g.1.dedup) {r : Clause Nat}
    (hr : r ∈ AffineCertificate.rows (colourGate v)) :
    AffineCertificate.eligible (rawColourQuery g) r = true := by
  have localGate : AffineCertificate.gateAt r = colourGate v ∧ r.length = 3 := by
    simp only [AffineCertificate.rows,colourGate,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  unfold AffineCertificate.eligible
  rw [localGate.1,localGate.2]
  exact Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr fun _ found =>
    AffineCertificate.covers_of_mem (gate_rows_present hv found)⟩

private theorem gate_extract (v : Nat) :
    (AffineCertificate.rows (colourGate v)).map (AffineCertificate.equation ∘ AffineCertificate.gateAt) =
      List.replicate 4 (colourEquation v) := rfl

theorem raw_colour_equations (g : ColourGraph) :
    MixedAffine.equations (rawColourQuery g) = repeatedColourEquations g.1.dedup := by
  let f := rawColourQuery g
  let bank := gateBank g.1.dedup
  have rawParts : f = bank ++ (colourQuery g).2 := rfl
  have gateWidth {r : Clause Nat} (hr : r ∈ bank) : r.length = 3 := by
    obtain ⟨v,_,part⟩ := List.mem_flatMap.mp hr
    simp only [AffineCertificate.rows,colourGate,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl | rfl | rfl <;> rfl
  have noUnits : f.filter MixedAffine.isUnit = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    rw [rawParts,List.mem_append] at hr
    rcases hr with localRow | edge
    · simp [MixedAffine.isUnit,gateWidth localRow]
    · simp [MixedAffine.isUnit,(colour_edges_positive edge).1]
  have keep : bank.filter (AffineCertificate.eligible f) = bank := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨v,hv,part⟩ := List.mem_flatMap.mp hr
    exact gate_rows_eligible hv part
  have reject : (colourQuery g).2.filter (AffineCertificate.eligible f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [AffineCertificate.eligible,(colour_edges_positive hr).1]
  have filtered : f.filter (AffineCertificate.eligible f) = bank := by
    calc
      _ = (bank ++ (colourQuery g).2).filter (AffineCertificate.eligible f) :=
        congrArg (List.filter (AffineCertificate.eligible f)) rawParts
      _ = _ := by rw [List.filter_append,keep,reject,List.append_nil]
  change MixedAffine.equations f = _
  rw [MixedAffine.equations,AffineCertificate.extract,noUnits,List.map_nil,List.append_nil,filtered]
  simp only [bank,gateBank,repeatedColourEquations,List.map_flatMap]
  apply congrArg (fun k => g.1.dedup.flatMap k)
  funext v
  exact gate_extract v

theorem mem_repeated_colour {vs : List Nat} {e : Eqn} :
    e ∈ repeatedColourEquations vs ↔ ∃ v ∈ vs,e = colourEquation v := by
  simp [repeatedColourEquations,List.mem_flatMap]

private theorem false_holds {vs : List Nat} : (repeatedColourEquations vs).Holds (fun _ => false) := by
  intro e he
  obtain ⟨v,_,rfl⟩ := mem_repeated_colour.mp he
  rfl

theorem raw_colour_retains_edges (g : ColourGraph) :
    AffineAbsorption.retain (MixedAffine.equations (rawColourQuery g),rawColourQuery g) = (colourQuery g).2 := by
  rw [raw_colour_equations]
  change (gateBank g.1.dedup ++ (colourQuery g).2).filter _ = _
  rw [List.filter_append]
  have removeGates : (gateBank g.1.dedup).filter (fun r =>
      !ConsequenceClosure.affineImplies (repeatedColourEquations g.1.dedup) r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,hv,within⟩ := List.mem_flatMap.mp hr
    have implied : ConsequenceClosure.affineImplies (repeatedColourEquations g.1.dedup) r = true := by
      apply (AffineAbsorption.affineImplies_exact ..).mpr
      intro a on
      have parity : (AffineCertificate.equation (colourGate v)).Holds a :=
        on _ (mem_repeated_colour.mpr ⟨v,hv,rfl⟩)
      exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation ..).mpr parity) r within
    simp [implied]
  have keepEdges : (colourQuery g).2.filter (fun r =>
      !ConsequenceClosure.affineImplies (repeatedColourEquations g.1.dedup) r) = (colourQuery g).2 := by
    apply List.filter_eq_self.mpr
    intro r hr
    cases result : ConsequenceClosure.affineImplies (repeatedColourEquations g.1.dedup) r
    · rfl
    · have implied := (AffineAbsorption.affineImplies_exact ..).mp result _ false_holds
      obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp implied
      exact (Bool.false_ne_true (bit.trans ((colour_edges_positive hr).2 l hl))).elim
  rw [removeGates,keepEdges,List.nil_append]

theorem raw_colour_prepared (g : ColourGraph) :
    AffineAbsorption.prepare (rawColourQuery g,[]) =
      ((repeatedColourEquations g.1.dedup,(colourQuery g).2),[]) := by
  change ((MixedAffine.equations (rawColourQuery g),
    AffineAbsorption.retain (MixedAffine.equations (rawColourQuery g),rawColourQuery g)),[]) = _
  rw [raw_colour_retains_edges,raw_colour_equations]

private theorem edge_name_present {g : ColourGraph} (live : Incident g) {v : Nat} (hv : v ∈ g.1) (c : Color) :
    key v c ∈ (colourQuery g).2.vars := by
  obtain ⟨e,he,reach⟩ := live v hv
  refine CNF.mem_vars.mpr ⟨invertRow (forbid e c),List.mem_map_of_mem (outside_used he c),true,?_⟩
  change (key v c,true) ∈ [(key e.1 c,true),(key e.2 c,true)]
  rcases reach with left | right
  · simp [left]
  · simp [right]

theorem raw_colour_projects_no_names {g : ColourGraph} (live : Incident g) :
    AffineAbsorption.hidden (AffineAbsorption.prepare (rawColourQuery g,[])) = [] := by
  rw [raw_colour_prepared]
  unfold AffineAbsorption.hidden
  apply List.filter_eq_nil_iff.mpr
  intro x used
  obtain ⟨e,he,hx⟩ := XORSAT.mem_labels.mp used
  obtain ⟨v,hv,rfl⟩ := mem_repeated_colour.mp he
  obtain ⟨c,rfl⟩ := scope_mem.mp hx
  simp [edge_name_present live (List.mem_dedup.mp hv) c]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
