import ResidualColourNeighbourhoodBoundaryNAENeutralLinearWiresReduction
import ResidualNonGrowingPivotLinearPacketResidual

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

open Cslib.Logic.PL
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket (SourceLinear)

set_option maxRecDepth 18500
set_option maxHeartbeats 3600000

def Endpoint (s : Site) (v : Nat) : Prop := v = s.left ∨ v = s.right ∨ v = s.trigger
def GateEndpoint (s : Site) (v : Nat) : Prop := v = s.left ∨ v = s.trigger

theorem endpoints_distinct {s : Site} (placed : Placed s) :
    s.left ≠ s.right ∧ s.left ≠ s.trigger ∧ s.right ≠ s.trigger := by
  rcases placed with rfl | ⟨v,rfl⟩ | ⟨v,rfl⟩ <;>
    simp [header,forward,backward,primary,duplicate,atCell]

theorem internal_not_endpoint {s t : Site} (placedS : Placed s) (placedT : Placed t) {v : Nat}
    (inside : internal s v) : ¬ Endpoint t v := by
  rcases placedS with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases placedT with rfl | ⟨y,rfl⟩ | ⟨y,rfl⟩ <;>
    simp only [internal,Endpoint,header,forward,backward,primary,duplicate,atCell] at * <;> omega

theorem internal_unique {s t : Site} (placedS : Placed s) (placedT : Placed t) {v : Nat}
    (inS : internal s v) (inT : internal t v) : s = t := by
  rcases placedS with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases placedT with rfl | ⟨y,rfl⟩ | ⟨y,rfl⟩ <;>
    simp only [internal,header,forward,backward,atCell] at inS inT <;>
    first | rfl | (exfalso; omega) | (congr 1; omega)

theorem gate_pair_unique {s t : Site} (placedS : Placed s) (placedT : Placed t) {u v : Nat}
    (apart : u ≠ v) (su : GateEndpoint s u) (sv : GateEndpoint s v)
    (tu : GateEndpoint t u) (tv : GateEndpoint t v) : s = t := by
  rcases placedS with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases placedT with rfl | ⟨y,rfl⟩ | ⟨y,rfl⟩ <;>
    simp only [GateEndpoint,header,forward,backward,primary,atCell] at su sv tu tv <;>
    first | rfl | (exfalso; omega) | (congr 1; omega)

theorem primary_endpoint_unique {s : Site} (placed : Placed s) {u v : Nat}
    (left : Endpoint s (primary u)) (right : Endpoint s (primary v)) : primary u = primary v := by
  rcases placed with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    simp only [Endpoint,header,forward,backward,primary,duplicate,atCell] at * <;> omega

theorem primary_not_internal {s : Site} (placed : Placed s) (v : Nat) : ¬ internal s (primary v) :=
  fun inside => internal_not_endpoint placed (.inr (.inr ⟨v,rfl⟩)) inside (.inl rfl)

def pattern : Formula := [(0,true),(2,false),(7,true)] :: template

def wholeName (s : Site) (k : Nat) : Nat := if k = 7 then s.trigger else address s k
def wholeTag (s : Site) (k : Nat) : Nat × Bool := (wholeName s k,k == 2)
def encodeRow (s : Site) (r : Row) : Row := r.map (SignedPropagationSubstitution.rename (wholeTag s))

theorem block_map (s : Site) : block s = pattern.map (encodeRow s) := by
  change gate s :: body s = gate s :: template.map (encodeRow s)
  congr 1

theorem encode_names (s : Site) (r : Row) :
    (encodeRow s r).map Prod.fst = (r.map Prod.fst).map (wholeName s) := by
  simp [encodeRow,List.map_map,Function.comp_def,SignedPropagationSubstitution.rename,wholeTag]

private theorem pattern_bounds {r : Row} (used : r ∈ pattern) {x : Nat} (inRow : x ∈ r.map Prod.fst) : x < 8 := by
  rcases List.mem_cons.mp used with rfl | core
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at inRow
    rcases inRow with rfl | rfl | rfl <;> decide
  · obtain ⟨l,lit,rfl⟩ := List.mem_map.mp inRow
    exact (template_bounds core lit).trans (by decide)

private theorem whole_zero (s : Site) : wholeName s 0 = s.left := rfl
private theorem whole_one (s : Site) : wholeName s 1 = s.right := rfl
private theorem whole_seven (s : Site) : wholeName s 7 = s.trigger := rfl

private theorem whole_inside (s : Site) {k : Nat} (lower : 2 ≤ k) (upper : k < 7) :
    wholeName s k = s.start + (k - 2) := by
  have n0 : k ≠ 0 := by omega
  have n1 : k ≠ 1 := by omega
  have n7 : k ≠ 7 := by omega
  simp [wholeName,address,n0,n1,n7]

theorem whole_injective {s : Site} (placed : Placed s) {x y : Nat} (hx : x < 8) (hy : y < 8)
    (same : wholeName s x = wholeName s y) : x = y := by
  obtain ⟨uv,uz,vz⟩ := endpoints_distinct placed
  have au : ¬ internal s s.left := fun found => internal_not_endpoint placed placed found (.inl rfl)
  have av : ¬ internal s s.right := fun found => internal_not_endpoint placed placed found (.inr (.inl rfl))
  have az : ¬ internal s s.trigger := fun found => internal_not_endpoint placed placed found (.inr (.inr rfl))
  unfold internal at au av az
  have xCases : x = 0 ∨ x = 1 ∨ x = 7 ∨ (2 ≤ x ∧ x < 7) := by omega
  have yCases : y = 0 ∨ y = 1 ∨ y = 7 ∨ (2 ≤ y ∧ y < 7) := by omega
  rcases xCases with rfl | rfl | rfl | insideX <;> rcases yCases with rfl | rfl | rfl | insideY
  all_goals try rw [whole_inside s insideX.1 insideX.2] at same
  all_goals try rw [whole_inside s insideY.1 insideY.2] at same
  all_goals try simp only [whole_zero,whole_one,whole_seven] at same
  all_goals omega

theorem block_exact {s : Site} (placed : Placed s) : (block s).IsExactThreeDistinct := by
  have shape : pattern.IsExactThreeDistinct := (Cslib.Complexity.EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)
  intro r used
  rw [block_map] at used
  obtain ⟨q,src,rfl⟩ := List.mem_map.mp used
  have ⟨len,unique⟩ := shape q src
  refine ⟨by simpa [encodeRow] using len,?_⟩
  rw [encode_names]
  apply (List.nodup_map_iff_inj_on unique).mpr
  exact fun _ first _ second same => whole_injective placed (pattern_bounds src first) (pattern_bounds src second) same

theorem wired_exact {f : Formula} (shape : f.IsExactThreeDistinct) : (wired f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with old | added
  · exact JointFixed.relabel_ternary primary primary_injective shape r old
  · obtain ⟨s,listed,r⟩ := List.mem_flatMap.mp added
    exact block_exact (sites_placed listed) _ r

def LinearRows (f : Formula) : Prop :=
  ∀ r ∈ f, ∀ q ∈ f, ∀ u ∈ r.map Prod.fst, ∀ v ∈ r.map Prod.fst,
    u ≠ v → u ∈ q.map Prod.fst → v ∈ q.map Prod.fst → r = q

private theorem pattern_linear : LinearRows pattern := by
  have intersection : ∀ r ∈ pattern, ∀ q ∈ pattern, r ≠ q →
      ((r.map Prod.fst).toFinset ∩ (q.map Prod.fst).toFinset).card ≤ 1 := by
    unfold pattern template lines
    decide +kernel
  intro r haveR q haveQ u ur v vr apart uq vq
  by_contra different
  have small := intersection r haveR q haveQ different
  have large := Finset.one_lt_card_iff.mpr ⟨u,v,
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ur,List.mem_toFinset.mpr uq⟩,
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr vr,List.mem_toFinset.mpr vq⟩,apart⟩
  omega

theorem block_linear {s : Site} (placed : Placed s) : LinearRows (block s) := by
  intro r rIn q qIn u ur v vr apart uq vq
  rw [block_map] at rIn qIn
  obtain ⟨r,rawR,rfl⟩ := List.mem_map.mp rIn
  obtain ⟨q,rawQ,rfl⟩ := List.mem_map.mp qIn
  rw [encode_names] at ur vr uq vq
  obtain ⟨x,xr,rfl⟩ := List.mem_map.mp ur
  obtain ⟨y,yr,rfl⟩ := List.mem_map.mp vr
  obtain ⟨x',xq,eqX⟩ := List.mem_map.mp uq
  obtain ⟨y',yq,eqY⟩ := List.mem_map.mp vq
  have sameX := whole_injective placed (pattern_bounds rawQ xq) (pattern_bounds rawR xr) eqX
  have sameY := whole_injective placed (pattern_bounds rawQ yq) (pattern_bounds rawR yr) eqY
  apply congrArg (encodeRow s)
  exact pattern_linear r rawR q rawQ x xr y yr (fun same => apart (congrArg (wholeName s) same))
    (sameX ▸ xq) (sameY ▸ yq)

#print axioms internal_unique
#print axioms gate_pair_unique
#print axioms wired_exact
#print axioms block_linear

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
