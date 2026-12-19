import ResidualColourPaletteQuotient
import ResidualColourSignedPairProjectionNative
import ResidualColourPairQuotient

namespace CanonicalResidual.ColourApexFold.SignedPairs.PaletteFlags

open Cslib.Logic.PL Cslib.Complexity PhaseJoin

abbrev Flags := List (Nat × Bool)
abbrev Problem := Cover × Flags

def answer (fs : Flags) (x : Nat) : Bool := TileKeys.lookup false fs x

def label (w : Nat) (fs : Flags) (e : Link) : Link :=
  (e.1,e.2.1,answer fs (query w e.1 e.2.1))

def relabelled (q : Problem) : Cover :=
  let w := stride q.1
  (q.1.1,(openLinks q.1).map (label w q.2))

def Matches (q : Problem) (m : Palette) : Prop :=
  ∀ e ∈ openLinks q.1,(m e.1 == m e.2.1) = answer q.2 (query (stride q.1) e.1 e.2.1)

theorem relabelled_scoped (q : Problem) : openLinks (relabelled q) = (relabelled q).2 := by
  unfold openLinks
  apply List.filter_eq_self.mpr
  intro e listed
  obtain ⟨before,used,rfl⟩ := List.mem_map.mp listed
  have ⟨a,b⟩ := (open_link.mp used).2
  exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,List.contains_iff_mem.mpr b⟩

theorem relabelled_exact (q : Problem) (m : Palette) :
    PaletteQuotient.Realizes (relabelled q) m ↔ Matches q m := by
  unfold PaletteQuotient.Realizes Matches
  rw [relabelled_scoped]
  constructor
  · exact fun fit e listed => fit _ (List.mem_map_of_mem listed)
  · intro fit e listed
    obtain ⟨before,used,rfl⟩ := List.mem_map.mp listed
    exact fit before used

def affineCheck (q : Problem) : Bool :=
  AffineRows.test (projection q.1 []) (answer q.2)

theorem affine_exact {q : Problem} {m : Palette} (valid : Matches q m) :
    affineCheck q = true ↔ ∃ o,Fits q.1 m o := by
  have same {row : AffineEquation Nat} (listed : row ∈ projection q.1 []) :
      row.vars.map (answer q.2) = row.vars.map (valuation (stride q.1) m (fun _ => false)) := by
    apply List.map_congr_left
    intro v used
    rcases projection_labels listed used with ⟨i,never,_⟩ | ⟨e,live,rfl⟩
    · exact (List.not_mem_nil never).elim
    · have inside := (open_link.mp live).2
      rw [query_value (below_stride inside.1) (below_stride inside.2)]
      have bits : (m e.1 == m e.2.1) = decide (m e.1 = m e.2.1) :=
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])
      exact (valid e live).symm.trans bits
  have transfer : (projection q.1 []).Holds (answer q.2) ↔
      (projection q.1 []).Holds (valuation (stride q.1) m (fun _ => false)) := by
    unfold AffineSystem.Holds
    exact ⟨fun h row live => by unfold AffineEquation.Holds at *; rw [← same live]; exact h row live,
      fun h row live => by unfold AffineEquation.Holds at *; rw [same live]; exact h row live⟩
  rw [affineCheck,AffineRows.test_exact,transfer,projection_exact]
  simp

def hasLoop (g : Graph) : Bool := g.2.any fun e => e.1 == e.2

def reduce (q : Problem) : Option Graph :=
  if affineCheck q then
    let g := PaletteQuotient.graph (relabelled q)
    if hasLoop g then none else some g
  else none

theorem reduce_exact (q : Problem) :
    PairQuotient.Feasible (reduce q) ↔ ∃ m o,Matches q m ∧ Fits q.1 m o := by
  by_cases checked : affineCheck q = true
  · by_cases loop : PaletteQuotient.conflict (relabelled q) = true
    · change hasLoop (PaletteQuotient.graph (relabelled q)) = true at loop
      simp only [reduce,checked,loop,ite_true,PairQuotient.Feasible,Option.elim_none,false_iff]
      rintro ⟨m,_,matched,_⟩
      exact PaletteQuotient.conflict_no_palette loop ⟨m,(relabelled_exact ..).mpr matched⟩
    · change hasLoop (PaletteQuotient.graph (relabelled q)) ≠ true at loop
      simp only [reduce,checked,ite_true,ite_eq_right loop,PairQuotient.Feasible,Option.elim_some]
      rw [PaletteQuotient.colourable_exact]
      constructor
      · rintro ⟨m,fit⟩
        have agreement := (relabelled_exact ..).mp fit
        obtain ⟨o,good⟩ := (affine_exact agreement).mp checked
        exact ⟨m,o,agreement,good⟩
      · rintro ⟨m,_,agreement,_⟩
        exact ⟨m,(relabelled_exact ..).mpr agreement⟩
  · simp only [reduce,ite_eq_right checked,PairQuotient.Feasible,Option.elim_none,false_iff]
    rintro ⟨m,o,agreement,fits⟩
    exact checked ((affine_exact agreement).mpr ⟨o,fits⟩)

end CanonicalResidual.ColourApexFold.SignedPairs.PaletteFlags
