import ResidualProbeSharedSeedPairPendantNative

/-! Four conditional cover costs reduce to six representatives under monotone continuation. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity

structure Costs where
  neither : Nat
  left : Nat
  right : Nat
  both : Nat
  deriving DecidableEq, Repr

def Costs.value (t : Costs) (x y : Bool) : Nat :=
  match x,y with
  | false,false => t.neither
  | true,false => t.left
  | false,true => t.right
  | true,true => t.both

def Costs.Monotone (t : Costs) : Prop :=
  t.both ≤ t.left ∧ t.both ≤ t.right ∧ t.left ≤ t.neither ∧ t.right ≤ t.neither

inductive Mode
  | free | edge | left | right | both | common
  deriving DecidableEq, Repr

def mode (t : Costs) : Mode :=
  if t.right ≤ t.both then
    if t.left ≤ t.both then
      if t.neither ≤ t.both then .free else .edge
    else .right
  else if t.left ≤ t.both then .left
  else if t.neither ≤ t.both+1 then .common else .both

def permitted (m : Mode) (x y z : Bool) : Prop :=
  match m with
  | .free => True
  | .edge => x = true ∨ y = true
  | .left => x = true
  | .right => y = true
  | .both => x = true ∧ y = true
  | .common => (x = true ∨ z = true) ∧ (y = true ∨ z = true)

def links (m : Mode) (u v w : Nat) : Edges :=
  match m with
  | .free => []
  | .edge => [(u,v)]
  | .left => [(u,u)]
  | .right => [(v,v)]
  | .both => [(u,u),(v,v)]
  | .common => [(u,w),(v,w)]

theorem links_exact (m : Mode) (u v w : Nat) (s : Finset Nat) :
    edgeCover (links m u v w) s ↔ permitted m (decide (u ∈ s)) (decide (v ∈ s)) (decide (w ∈ s)) := by
  cases m <;> simp [links,edgeCover,permitted]

def bit (x : Bool) : Nat := if x then 1 else 0

structure Plan where
  addLeft : Bool
  addRight : Bool
  addPrivate : Bool
  deriving DecidableEq, Repr

def plan (m : Mode) (x y : Bool) : Plan :=
  match m with
  | .free => ⟨false,false,false⟩
  | .edge => ⟨!(x || y),false,false⟩
  | .left => ⟨!x,false,false⟩
  | .right => ⟨false,!y,false⟩
  | .both => ⟨!x,!y,false⟩
  | .common => ⟨false,false,!(x && y)⟩

def Plan.charge (p : Plan) : Nat := bit p.addLeft + bit p.addRight + bit p.addPrivate

theorem plan_permitted (m : Mode) (x y : Bool) :
    permitted m (x || (plan m x y).addLeft) (y || (plan m x y).addRight) (plan m x y).addPrivate := by
  cases m <;> cases x <;> cases y <;> simp [permitted,plan]

theorem plan_private_mode {m : Mode} {x y : Bool} (used : (plan m x y).addPrivate = true) :
    m = .common := by
  cases m <;> simp [plan] at used ⊢

theorem plan_bound (t : Costs) (ordered : t.Monotone) (x y : Bool) :
    t.both+(plan (mode t) x y).charge ≤ t.value x y := by
  rcases ordered with ⟨bl,br,ln,rn⟩
  unfold mode
  split
  · split
    · split <;> cases x <;> cases y <;> simp [plan,Plan.charge,bit,Costs.value] <;> omega
    · cases x <;> cases y <;> simp [plan,Plan.charge,bit,Costs.value] <;> omega
  · split
    · cases x <;> cases y <;> simp [plan,Plan.charge,bit,Costs.value] <;> omega
    · split <;> cases x <;> cases y <;> simp [plan,Plan.charge,bit,Costs.value] <;> omega

theorem permitted_bound (t : Costs) (ordered : t.Monotone) (x y z : Bool)
    (valid : permitted (mode t) x y z) : t.value x y ≤ t.both+bit z := by
  rcases ordered with ⟨bl,br,ln,rn⟩
  unfold mode at valid
  split at valid
  · split at valid
    · split at valid <;> cases x <;> cases y <;> cases z <;>
        simp [permitted,bit,Costs.value] at valid ⊢ <;> omega
    · cases x <;> cases y <;> cases z <;> simp [permitted,bit,Costs.value] at valid ⊢ <;> omega
  · split at valid
    · cases x <;> cases y <;> cases z <;> simp [permitted,bit,Costs.value] at valid ⊢ <;> omega
    · split at valid <;> cases x <;> cases y <;> cases z <;>
        simp [permitted,bit,Costs.value] at valid ⊢ <;> omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary
