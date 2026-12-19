import ResidualChainResourceHardnessNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.Hardness.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def source (sign : Bool) : CNF Nat :=
  [[(0,true)],[(0,false),(1,sign)],[(0,true),(2,true)],[(1,true)]]

theorem same_guard_opposite_answers : (encode (source true)).Satisfiable ∧ ¬ (encode (source false)).Satisfiable := by
  rw [encode_sat,encode_sat]
  constructor
  · exact ⟨fun _ => true,by decide +kernel⟩
  · rintro ⟨a,model⟩
    have row := (CNF.eval_eq_true_iff ..).mp model
    have x : a 0 = true := by
      simpa [Clause.eval_cons,Literal.eval] using row [(0,true)] (by simp [source])
    have y : a 1 = true := by
      simpa [Clause.eval_cons,Literal.eval] using row [(1,true)] (by simp [source])
    simpa [Clause.eval_cons,Literal.eval,x,y] using row [(0,false),(1,false)] (by simp [source])

theorem resource_matcher_declines_both :
    checked (encode (source true)) = true ∧ inspect (encode (source true)) = none ∧
      checked (encode (source false)) = true ∧ inspect (encode (source false)) = none := by
  decide +kernel

theorem three_signed_offers :
    clash (collisionTable (encode (source true))) (ticket (0,true)) (ticket (0,false)) = true ∧
    (demands (encode (source true))).take 3 =
      [[ticket (0,true)],[ticket (1,true),ticket (0,false)],[ticket (2,true),ticket (0,true)]] := by
  decide +kernel

end CanonicalResidual.ChainMatching.Resources.Lifting.Hardness.Controls
