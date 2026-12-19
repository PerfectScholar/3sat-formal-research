import ResidualNAEGuardQuotientNative

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient

open Cslib.Logic.PL
open NAEMotif (Lit neg holds nae)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 2200000
set_option maxRecDepth 5100

def arc (g x y : Lit) : CNF Nat := nae g x (neg y)

def Arc (f : CNF Nat) (g x y : Lit) : Prop := arc g x y ⊆ f

private theorem arc_order {f : CNF Nat} {g x y : Lit} {a : Nat → Bool}
    (edge : Arc f g x y) (model : f.eval a = true) :
    if g.eval a then x.eval a ≤ y.eval a else y.eval a ≤ x.eval a := by
  have good : (arc g x y).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp model c (edge hc))
  rw [arc,NAEMotif.nae_eval,NAEMotif.neg_eval] at good
  cases hg : g.eval a <;> cases hx : x.eval a <;> cases hy : y.eval a <;> simp_all [holds]

theorem guard_paths_force_equality {f : CNF Nat} {g x y : Lit}
    (toward : Relation.ReflTransGen (Arc f g) x y)
    (back : Relation.ReflTransGen (Arc f g) y x)
    {a : Nat → Bool} (model : f.eval a = true) : x.eval a = y.eval a := by
  have order {u v : Lit} (seen : Relation.ReflTransGen (Arc f g) u v) :
      if g.eval a then u.eval a ≤ v.eval a else v.eval a ≤ u.eval a := by
    induction seen with
    | refl => cases g.eval a <;> simp
    | tail _ edge ih =>
      have next := arc_order edge model
      cases h : g.eval a <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at ih next ⊢
      · exact next.trans ih
      · exact ih.trans next
  have left := order toward
  have right := order back
  cases h : g.eval a <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at left right
  · exact le_antisymm right left
  · exact le_antisymm left right

namespace Controls

def ring (guard x y z w : Nat) (flipped : Bool := false) : CNF Nat :=
  arc (guard,true) (x,true) (y,true) ++ arc (guard,true) (y,true) (z,true) ++
    arc (guard,true) (z,true) (w,true) ++ arc (guard,!flipped) (w,true) (x,true)

def joined (flipped : Bool) : CNF Nat := ring 8 0 1 2 3 ++ ring 9 3 4 5 6 flipped

def pinned (flipped : Bool) : CNF Nat := [[(0,false)],[(6,true)]] ++ joined flipped

theorem old_motif_stalls : NAEMotif.pick (joined false) = none := by
  decide +kernel

theorem joined_representative :
    SignedQuotient.substitution (state (aggregate (joined false))) 6 = (0,false) := by
  decide +kernel

theorem joined_reduces : reduce (joined false) = [] := by
  decide +kernel

theorem sign_contrast : solve (pinned false) = some false ∧ solve (pinned true) = some true := by
  decide +kernel

end Controls
end CanonicalResidual.LiteralSelector.NAEGuardQuotient
