import ResidualAffineSignalExteriorSupportCliqueCoreEncodingNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_valid)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent)

set_option maxRecDepth 7700
set_option maxHeartbeats 5400000

theorem encode_rows (cap : Nat) (f : CNF Nat) : ∀ r ∈ encode cap f,
    (r.length = 2 ∧ Entry.positive r = false) ∨ (r.length = 3 ∧ Entry.positive r = true) := by
  intro row listed
  rcases List.mem_append.mp listed with binary | long
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp binary
    exact .inl ⟨rfl,rfl⟩
  · obtain ⟨xs,used,rfl⟩ := List.mem_map.mp long
    have count : xs.length = 3 := by
      rcases List.mem_append.mp used with padding | original
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp padding
        rfl
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp original
        rfl
    exact .inr ⟨by simp [positiveClause,count],by simp [Entry.positive,positiveClause,List.all_map,Function.comp_def]⟩

private def same : CNF Nat := [[(0,true)],[(0,true)]]
private def opposite : CNF Nat := [[(0,true)],[(0,false)]]

theorem paired_encoder_answers (cap : Nat) : (encode cap same).Satisfiable ∧ ¬ (encode cap opposite).Satisfiable := by
  refine ⟨(encode_exact cap same).mpr ⟨by decide,⟨fun _ => true,rfl⟩⟩,?_⟩
  intro accepted
  obtain ⟨_,a,valid⟩ := (encode_exact cap opposite).mp accepted
  cases b : a 0 <;> simp [opposite,CNF.eval_cons,Clause.eval_cons,Literal.eval,b] at valid

theorem paired_encoder_declines (cap : Nat) : solveCNF cap (encode cap same) = none ∧ solveCNF cap (encode cap opposite) = none :=
  ⟨encode_undecided cap same,encode_undecided cap opposite⟩

theorem adjacency_determined_by_vars {cap : Nat} {f g : CNF Nat} (hf : Legal f) (hg : Legal g)
    (sameVars : ∀ x,x ∈ f.vars ↔ x ∈ g.vars) (x y : Nat) :
    adjacent (graph (prepare cap f)).1 x y = adjacent (graph (prepare cap g)).1 x y := by
  have keySame (i : Nat) : i ∈ keys cap f ↔ i ∈ keys cap g := by
    simp only [keys,List.mem_append,List.mem_map,List.mem_dedup,sameVars]
  have sameNodes (x : Nat) : x ∈ viable (prepare cap f) ↔ x ∈ viable (prepare cap g) := by
    simp only [viable_port hf,viable_port hg,keySame]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨hx,hy,_⟩ := (Triangle.adjacent_models (board_binary (keys cap f))).mp yes
    exact (adjacent_iff_owner hg ((sameNodes x).mp hx) ((sameNodes y).mp hy)).mpr
      ((adjacent_iff_owner hf hx hy).mp yes)
  · intro yes
    obtain ⟨hx,hy,_⟩ := (Triangle.adjacent_models (board_binary (keys cap g))).mp yes
    exact (adjacent_iff_owner hf ((sameNodes x).mpr hx) ((sameNodes y).mpr hy)).mpr
      ((adjacent_iff_owner hg hx hy).mp yes)

theorem paired_encoder_graph (cap : Nat) (x y : Nat) :
    adjacent (graph (prepare cap (legalize same))).1 x y = adjacent (graph (prepare cap (legalize opposite))).1 x y :=
  adjacency_determined_by_vars (legalize_valid same) (legalize_valid opposite) (fun _ => Iff.rfl) x y

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding
