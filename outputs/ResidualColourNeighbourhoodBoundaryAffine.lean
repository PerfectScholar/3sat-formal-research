import ResidualColourNeighbourhoodBoundaryNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Affine

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ParityElimination (ParityCNF ParityLiteral parityEval evalSupport)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (key)
open CanonicalResidual.BinaryFrameMonomials (center)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (coloring)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 18000
set_option maxHeartbeats 1350000

def bitLabels (port : Nat) : Nat × Nat := (key port 1,key port 2)

def readPaint (a : Nat → Bool) (v : Nat) : Fin 3 :=
  if a (bitLabels v).2 then 2 else if a (bitLabels v).1 then 1 else 0

def paintBits (paint : Nat → Fin 3) (x : Nat) : Bool :=
  (decide (x % 3 = 1) && decide (paint (x / 3) = 1)) ||
    (decide (x % 3 = 2) && decide (paint (x / 3) = 2))

private theorem paintBits_low (paint : Nat → Fin 3) (v : Nat) :
    paintBits paint (bitLabels v).1 = decide (paint v = 1) := by
  have r : (3*v+1)%3 = 1 := by omega
  have q : (3*v+1)/3 = v := by omega
  simp [paintBits,bitLabels,key,r,q]

private theorem paintBits_high (paint : Nat → Fin 3) (v : Nat) :
    paintBits paint (bitLabels v).2 = decide (paint v = 2) := by
  have r : (3*v+2)%3 = 2 := by omega
  have q : (3*v+2)/3 = v := by omega
  simp [paintBits,bitLabels,key,r,q]

private theorem read_third (a : Nat → Bool) (v : Nat) : readPaint a v = 2 ↔ a (bitLabels v).2 = true := by
  cases h : a (bitLabels v).2 <;> cases l : a (bitLabels v).1 <;>
    simp only [readPaint,h,l,Bool.false_eq_true,ite_false,ite_true] <;> decide

private theorem read_low {a : Nat → Bool} {v : Nat} (safe : a (bitLabels v).2 = true → a (bitLabels v).1 = false) :
    colourBit (readPaint a) v = a (bitLabels v).1 := by
  cases h : a (bitLabels v).2
  · cases l : a (bitLabels v).1 <;> simp only [colourBit,readPaint,h,l,Bool.false_eq_true,ite_false,ite_true] <;> decide
  · simp only [colourBit,readPaint,h,ite_true,safe h]
    decide

def portRows (third : List Nat) (v : Nat) : Equations :=
  let (low,high) := bitLabels v
  if third.contains v then [pin (high,true),pin (low,false)] else [pin (high,false)]

def parityRow (r : List ParityLiteral) : Eqn :=
  let (vars,bit) := r.headD ([],true)
  ⟨vars.map (fun v => (bitLabels v).1),bit⟩

def encodeSummary (ports : List Nat) (summary : Summary) : Equations :=
  ports.flatMap (portRows summary.1) ++ summary.2.map parityRow

def Regular (ports : List Nat) (summary : Summary) : Prop :=
  ∀ r ∈ summary.2, r.length ≤ 1 ∧ ∀ l ∈ r, l.1 ⊆ ports

private theorem boundary_row_regular (cache : Cache) (ports : List Nat) (v : Nat) (used : v ∈ ports) :
    ∀ r ∈ boundaryRow cache ports v, r.length ≤ 1 ∧ ∀ l ∈ r, l.1 ⊆ ports := by
  intro r listed
  cases found : boundaryRoot cache.2 ports v with
  | none => simp only [boundaryRow,found,Option.elim_none,List.not_mem_nil] at listed
  | some u =>
    have near : u ∈ ports := List.mem_of_find?_eq_some found
    by_cases same : u = v
    · subst u
      simp only [boundaryRow,found,Option.elim_some,beq_self_eq_true,ite_true,List.not_mem_nil] at listed
    · have apart : v ≠ u := fun eq => same eq.symm
      have eq : r = [([v,u],cache.1.contains v + cache.1.contains u)] := by
        simpa [boundaryRow,found,apart] using listed
      subst r
      refine ⟨Nat.le_refl 1,?_⟩
      intro l hl x hx
      obtain rfl := List.mem_singleton.mp hl
      rcases (show x = v ∨ x = u by simpa using hx) with rfl | rfl
      · exact used
      · exact near

theorem summarize_regular {q : Query} {s : Summary} (found : summarize q = some s) : Regular q.2 s := by
  rcases q with ⟨⟨g,third⟩,ports⟩
  let out := NeighbourhoodThird.outside g.2 third
  let base := center (coloring out)
  change (if independent g.2 third then fromOutside ports third out else none) = some s at found
  split at found
  · change (if validSide out base then some (ports.filter third.contains,boundaryRows out base (freePorts ports third))
      else none) = some s at found
    by_cases yes : validSide out base = true
    · rw [ite_eq_left yes] at found
      rw [← Option.some.inj found]
      intro r listed
      obtain ⟨v,inside,observed⟩ := List.mem_flatMap.mp listed
      have bundle := boundary_row_regular (base,Batch.routes out) (freePorts ports third) v inside r observed
      exact ⟨bundle.1,fun l used x hx => (List.mem_filter.mp (bundle.2 l used hx)).1⟩
    · rw [ite_eq_right yes] at found
      contradiction
  · contradiction

theorem summaries_regular {g : Graph} {ports : List Nat} {s : Summary} (used : s ∈ summaries g ports) :
    Regular ports s := by
  obtain ⟨_,_,reported⟩ := List.mem_filterMap.mp used
  exact summarize_regular reported

private theorem port_rows_exact (third : List Nat) (v : Nat) (a : Nat → Bool) :
    (portRows third v).Holds a ↔
      (a (bitLabels v).2 = true ↔ v ∈ third) ∧
        (a (bitLabels v).2 = true → a (bitLabels v).1 = false) := by
  by_cases mark : v ∈ third
  · cases h : a (bitLabels v).2 <;> cases l : a (bitLabels v).1 <;>
      simp [portRows,mark,h,l,AffineSystem.Holds,AffineClauseVolume.pin_holds]
  · cases h : a (bitLabels v).2 <;> simp [portRows,mark,h,AffineSystem.Holds,AffineClauseVolume.pin_holds]

private theorem parity_row_exact {ports : List Nat} {r : List ParityLiteral} (width : r.length ≤ 1)
    (scopedRow : ∀ l ∈ r, l.1 ⊆ ports) {a b : Nat → Bool}
    (reads : ∀ v ∈ ports, a (bitLabels v).1 = b v) :
    (parityRow r).Holds a ↔ r.any (fun l => evalSupport l.1 b == l.2) = true := by
  cases r with
  | nil => simp [parityRow,AffineEquation.Holds,Bool.zero_eq_false]
  | cons l rest =>
    have done : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at width
      omega
    subst rest
    have bits : (l.1.map fun v => a (bitLabels v).1) = l.1.map b :=
      List.map_congr_left fun v used => reads v (scopedRow l (by simp) used)
    simp only [parityRow,List.headD_cons,AffineEquation.Holds,List.map_map,Function.comp_def,evalSupport,
      List.any_cons,List.any_nil,Bool.or_false,beq_iff_eq,bits]

private theorem rows_read {ports : List Nat} {r : Summary} (regular : Regular ports r) {a b : Nat → Bool}
    (reads : ∀ v ∈ ports, a (bitLabels v).1 = b v) :
    AffineSystem.Holds (r.2.map parityRow) a ↔ parityEval r.2 b = true := by
  simp only [AffineSystem.Holds,List.forall_mem_map,parityEval,List.all_eq_true]
  exact ⟨fun h row used => (parity_row_exact (regular row used).1 (regular row used).2 reads).mp (h row used),
    fun h row used => (parity_row_exact (regular row used).1 (regular row used).2 reads).mpr (h row used)⟩

theorem encode_summary_reads {ports : List Nat} {report : Summary} (regular : Regular ports report)
    {a : Nat → Bool} (model : (encodeSummary ports report).Holds a) : Fits ports report (readPaint a) := by
  obtain ⟨markers,rows⟩ := (holds_append ..).mp model
  have flags (v : Nat) (used : v ∈ ports) := (port_rows_exact report.1 v a).mp
    (fun e he => markers e (List.mem_flatMap.mpr ⟨v,used,he⟩))
  refine ⟨fun v used => (read_third a v).trans (flags v used).1,?_⟩
  exact (rows_read regular (fun v used => (read_low (flags v used).2).symm)).mp rows

theorem encode_summary_lifts {ports : List Nat} {report : Summary} (regular : Regular ports report)
    {paint : Nat → Fin 3} (fit : Fits ports report paint) :
    (encodeSummary ports report).Holds (paintBits paint) := by
  apply (holds_append ..).mpr
  refine ⟨?_,(rows_read regular (fun v _ => paintBits_low paint v)).mpr fit.2⟩
  intro e he
  obtain ⟨v,used,h⟩ := List.mem_flatMap.mp he
  refine (port_rows_exact report.1 v _).mpr ⟨?_,?_⟩ e h
  · simpa only [paintBits_high,decide_eq_true_eq] using fit.1 v used
  · rw [paintBits_high,paintBits_low]
    intro marked
    simp only [decide_eq_true_eq] at marked
    rw [marked]
    decide

#print axioms summarize_regular
#print axioms encode_summary_reads
#print axioms encode_summary_lifts

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Affine
