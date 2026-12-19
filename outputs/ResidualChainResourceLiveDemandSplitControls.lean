import ResidualChainResourceLiveDemandSplitNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split.Controls

open Cslib.Logic.PL Cslib.Complexity

def source (sign : Bool) : CNF Nat :=
  [[(0,sign),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

private theorem exact_width (sign : Bool) : (source sign).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases sign <;> decide +kernel

theorem both_live_fixed : shapeCheck (Split.encode (source false)) = true ∧
    shapeCheck (Split.encode (source true)) = true :=
  ⟨encode_shape _ (exact_width false),encode_shape _ (exact_width true)⟩

theorem opposite_answers : ¬ (Split.encode (source false)).Satisfiable ∧ (Split.encode (source true)).Satisfiable := by
  rw [encode_sat,encode_sat]
  constructor
  · rintro ⟨a,model⟩
    let denied : Clause Nat := [(0,!a 0),(1,!a 1),(2,!a 2)]
    have used : denied ∈ source false := by
      cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> simp [denied,source,h0,h1,h2]
    have hit := (CNF.eval_eq_true_iff ..).mp model denied used
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> simp [denied,Clause.eval_cons,Literal.eval,h0,h1,h2] at hit
  · exact ⟨fun _ => true,by decide +kernel⟩

theorem demand_counts (sign : Bool) : (demands (Split.encode (source sign))).length = 56 := by
  rw [Split.encode,Hardness.demands_encode]
  cases sign <;> rfl

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split.Controls
