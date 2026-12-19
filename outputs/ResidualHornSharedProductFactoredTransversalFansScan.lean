import ResidualHornSharedProductFactoredTransversalFans

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)
open AffineClauseVolume (deny pin_holds)

set_option maxRecDepth 19000
set_option maxHeartbeats 3900000

abbrev Input := CNF Nat × Graph

def adjacent (g : Graph) (u v : Nat) : Bool := g.contains (u,v) || g.contains (v,u)

def outside (u i : Nat) : Bool := (u != slot i 0) && (u != slot i 1) && (u != slot i 2)

def tests (g : Graph) (u i : Nat) : Bool :=
  outside u i && adjacent g u (slot i 0) && adjacent g u (slot i 1) && adjacent g u (slot i 2)

def detects (p : Input) (u : Nat) : Bool :=
  (List.range (p.1.length+1)).any (tests p.2 u)

def centres (p : Input) : List Nat := (List.range (3*(p.1.length+1))).filter (detects p)

def keep (hit : List Nat) (e : Nat × Nat) : Bool := !hit.contains e.1 && !hit.contains e.2

def compile (p : Input) : Query :=
  let hit := centres p
  ((board p.1) ++ hit.map (fun x => pin (x,false)),
   (p.2.filter (keep hit)).map fun e => deny (edge e.1 e.2))

def solve (p : Input) : Option Bool := AffineCoverPairClosure.run (compile p)

theorem outside_exact (u i : Nat) : outside u i = true ↔ i ≠ u/3 := by
  simp only [outside,Bool.and_eq_true,bne_iff_ne,ne_eq]
  simp only [slot]
  omega

theorem detects_exact (p : Input) (u : Nat) : detects p u = true ↔ Fan p.1 p.2 u := by
  simp only [detects,List.any_eq_true,List.mem_range,Fan,tests,Bool.and_eq_true,outside_exact,
    adjacent,Bool.or_eq_true,List.contains_iff_mem,Adj]
  refine exists_congr (fun i => and_congr_right (fun _ => ?_))
  constructor
  · rintro ⟨⟨⟨other,a⟩,b⟩,c⟩
    refine ⟨other,fun j hj => ?_⟩
    have pick : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases pick with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  · rintro ⟨other,each⟩
    exact ⟨⟨⟨other,each 0 (by decide)⟩,each 1 (by decide)⟩,each 2 (by decide)⟩

theorem fan_centre_scope {p : Input} {u : Nat} (shape : Shaped p.1 p.2) (fan : Fan p.1 p.2 u) :
    u < 3*(p.1.length+1) := by
  obtain ⟨i,_,_,adj⟩ := fan
  rcases adj 0 (by decide) with h | h
  · have upper := (shape _ h).2.1
    omega
  · have upper := (shape _ h).2.2
    omega

theorem centres_exact {p : Input} (shape : Shaped p.1 p.2) (u : Nat) :
    u ∈ centres p ↔ Fan p.1 p.2 u := by
  rw [centres,List.mem_filter,detects_exact]
  exact ⟨And.right,fun fan => ⟨List.mem_range.mpr (fan_centre_scope shape fan),fan⟩⟩

theorem centres_empty_iff {p : Input} (shape : Shaped p.1 p.2) :
    centres p = [] ↔ AffineCoverGrouped.Saturation.offer (query p.1 p.2) = none := by
  rw [List.eq_nil_iff_forall_not_mem,no_grouped_offer_iff shape]
  exact forall_congr' fun u => not_congr (centres_exact shape u)

theorem compile_exact {p : Input} (shape : Shaped p.1 p.2) (a : Assignment) :
    AffineCoverClosure.Holds (compile p) a ↔ AffineCoverClosure.Holds (query p.1 p.2) a := by
  constructor
  · rintro ⟨on,remains⟩
    obtain ⟨base,pins⟩ := (holds_append ..).mp on
    refine ⟨base,?_⟩
    intro d used hd
    obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨hu,hv⟩ := (deny_edge ..).mp hd
    have notCentre (x : Nat) (hx : a x = true) : x ∉ centres p := by
      intro centre
      have off := (pin_holds ..).mp (pins _ (List.mem_map_of_mem centre))
      exact Bool.false_ne_true (off.symm.trans hx)
    have keeps : keep (centres p) (u,v) = true := by simp [keep,notCentre u hu,notCentre v hv]
    exact remains _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨he,keeps⟩)) hd
  · rintro ⟨base,old⟩
    refine ⟨(holds_append ..).mpr ⟨base,?_⟩,?_⟩
    · intro e used
      obtain ⟨x,centre,rfl⟩ := List.mem_map.mp used
      apply (pin_holds ..).mpr
      apply Bool.eq_false_iff.mpr
      intro live
      have covered := (pin_cover_iff_fan shape x).mpr ((centres_exact shape x).mp centre)
      obtain ⟨d,hd,_,_,_,on⟩ := covered a base ((pin_holds ..).mpr live)
      exact old d hd on
    · intro d used
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
      exact old _ (List.mem_map_of_mem (List.mem_filter.mp he).1)

theorem solve_exact {p : Input} (shape : Shaped p.1 p.2) {b : Bool} (hit : solve p = some b) :
    b = true ↔ AffineCoverLeaf.SAT (query p.1 p.2) :=
  (AffineCoverPairClosure.run_exact hit).trans (exists_congr (compile_exact shape))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans
