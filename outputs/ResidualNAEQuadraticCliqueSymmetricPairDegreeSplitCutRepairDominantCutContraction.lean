import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangleClean

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

namespace DominantCut

open ZeroDemand

set_option maxHeartbeats 2600000

def contact (center anchor : Nat) (w : Key × Nat) : Bool :=
  (w.1.1 == center && w.1.2 == anchor) || (w.1.2 == center && w.1.1 == anchor)

def other (center anchor : Nat) (w : Key × Nat) : Bool :=
  ZeroDemand.touches center w && !contact center anchor w && (w.1.1 != w.1.2)

def loadAt (center : Nat) (ds : Demands) : Nat :=
  (ds.map fun d => if d.1 == center then d.2 else 0).sum

def bond (center anchor : Nat) (ws : Wires) : Nat :=
  (ws.map fun w => if contact center anchor w then w.2 else 0).sum

def expense (center anchor : Nat) (ws : Wires) : Nat :=
  (ws.map fun w => if other center anchor w then w.2 else 0).sum

def moveName (center anchor v : Nat) : Nat := if v = center then anchor else v

def moveSide (center anchor : Nat) (s : Nat → Bool) : Nat → Bool :=
  fun v => s (moveName center anchor v)

def wireMove (center anchor : Nat) (w : Key × Nat) : Key × Nat :=
  ((moveName center anchor w.1.1,moveName center anchor w.1.2),w.2)

def active (w : Key × Nat) : Bool := w.1.1 != w.1.2 && w.2 != 0

def contractNetwork (center anchor : Nat) (q : Network) : Network :=
  (q.1.map (fun d => (moveName center anchor d.1,d.2)),(q.2.map (wireMove center anchor)).filter active)

def Dominates (q : Network) (center anchor : Nat) : Prop :=
  center ∈ names q ∧ anchor ∈ names q ∧ center ≠ anchor ∧
    loadAt center q.1+expense center anchor q.2 ≤ bond center anchor q.2

def gate (q : Network) (center anchor : Nat) : Bool :=
  (names q).contains center && (names q).contains anchor && (center != anchor) &&
    decide (loadAt center q.1+expense center anchor q.2 ≤ bond center anchor q.2)

def attempt (q : Network) (center anchor : Nat) : Option Network :=
  if gate q center anchor then some (contractNetwork center anchor q) else none

theorem gate_exact (q : Network) (center anchor : Nat) :
    gate q center anchor = true ↔ Dominates q center anchor := by
  simp [gate,Dominates,and_assoc]

private theorem load_move_bound (ds : Demands) (center anchor : Nat) (s : Nat → Bool) :
    mass ds s ≤ mass ds (moveSide center anchor s)+loadAt center ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have charge : (if s d.1 then d.2 else 0) ≤
        (if moveSide center anchor s d.1 then d.2 else 0)+(if d.1 == center then d.2 else 0) := by
      by_cases h : d.1 = center
      · simp [h]
        split <;> omega
      · simp [moveSide,moveName,h]
    simp only [mass,loadAt,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem wire_move_bound (center anchor : Nat) (s : Nat → Bool)
    (distinct : center ≠ anchor) (apart : s center ≠ s anchor) (w : Key × Nat) :
    (if moveSide center anchor s w.1.1 != moveSide center anchor s w.1.2 then w.2 else 0)+
      (if contact center anchor w then w.2 else 0) ≤
      (if s w.1.1 != s w.1.2 then w.2 else 0)+(if other center anchor w then w.2 else 0) := by
  rcases w with ⟨⟨u,v⟩,weight⟩
  by_cases left : u = center <;> by_cases right : v = center
  · simp [moveSide,moveName,contact,other,ZeroDemand.touches,left,right,distinct]
  · by_cases target : v = anchor
    · simp [moveSide,moveName,contact,other,ZeroDemand.touches,left,target,apart]
    · simp [moveSide,moveName,contact,other,ZeroDemand.touches,left,right,target,distinct,Ne.symm right]
      split <;> split <;> omega
  · by_cases target : u = anchor
    · simp [moveSide,moveName,contact,other,ZeroDemand.touches,right,target,Ne.symm apart]
    · simp [moveSide,moveName,contact,other,ZeroDemand.touches,left,right,target,distinct]
      split <;> split <;> omega
  · simp [moveSide,moveName,contact,other,ZeroDemand.touches,left,right]

theorem wire_move_account (ws : Wires) (center anchor : Nat) (s : Nat → Bool)
    (distinct : center ≠ anchor) (apart : s center ≠ s anchor) :
    capacity ws (moveSide center anchor s)+bond center anchor ws ≤ capacity ws s+expense center anchor ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have charge := wire_move_bound center anchor s distinct apart w
    simp only [capacity,bond,expense,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem active_capacity (ws : Wires) (s : Nat → Bool) :
    capacity (ws.filter active) s = capacity ws s := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : active w = true
    · simp only [List.filter_cons,h,ite_true]
      change (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity (ws.filter active) s =
        (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity ws s
      rw [ih]
    · have zero : w.1.1 = w.1.2 ∨ w.2 = 0 := by
        by_cases same : w.1.1 = w.1.2
        · exact .inl same
        · exact .inr (by simpa [active,same] using h)
      have off : active w = false := Bool.eq_false_iff.mpr fun yes => h yes
      simp only [List.filter_cons,off,Bool.false_eq_true,ite_false,ih]
      change capacity ws s = (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity ws s
      rcases zero with eq | eq <;> simp [eq]

theorem contracted_fields (center anchor : Nat) (q : Network) (s : Nat → Bool) :
    mass (contractNetwork center anchor q).1 s = mass q.1 (moveSide center anchor s) ∧
    capacity (contractNetwork center anchor q).2 s = capacity q.2 (moveSide center anchor s) := by
  constructor
  · simp only [contractNetwork,mass,List.map_map,Function.comp_def,moveSide]
    rfl
  · rw [contractNetwork,active_capacity]
    simp only [capacity,List.map_map,Function.comp_def,wireMove,moveSide]
    rfl

theorem round_violation {q : Network} {center anchor : Nat} (distinct : center ≠ anchor)
    (cheap : loadAt center q.1+expense center anchor q.2 ≤ bond center anchor q.2)
    {s : Nat → Bool} (bad : violates q s) :
    violates q (moveSide center anchor s) := by
  by_cases same : s center = s anchor
  · have eq : moveSide center anchor s = s := by
      funext v
      by_cases h : v = center <;> simp [moveSide,moveName,h,same]
    rwa [eq]
  · have cap := wire_move_account q.2 center anchor s distinct same
    have demand1 := load_move_bound q.1 center anchor s
    have demand2 := load_move_bound q.1 center anchor (fun v => !s v)
    change mass q.1 (fun v => !s v) ≤ mass q.1 (fun v => !(moveSide center anchor s) v)+loadAt center q.1 at demand2
    unfold violates at bad ⊢
    rw [lt_min_iff] at *
    constructor <;> omega

theorem contract_exact {q : Network} {center anchor : Nat} (safe : Dominates q center anchor) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (contractNetwork center anchor q) s := by
  have fields (s : Nat → Bool) :
      violates (contractNetwork center anchor q) s ↔ violates q (moveSide center anchor s) := by
    have one := contracted_fields center anchor q s
    have two := contracted_fields center anchor q (fun v => !s v)
    simp only [violates,one.1,one.2,two.1,moveSide]
    rfl
  constructor
  · rintro ⟨s,bad⟩
    exact ⟨s,(fields s).mpr (round_violation safe.2.2.1 safe.2.2.2 bad)⟩
  · rintro ⟨s,bad⟩
    exact ⟨_,(fields s).mp bad⟩

theorem attempt_exact {q out : Network} {center anchor : Nat} (hit : attempt q center anchor = some out) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates out s := by
  have can : gate q center anchor = true := by
    cases h : gate q center anchor
    · simp [attempt,h] at hit
    · rfl
  have eq : contractNetwork center anchor q = out := by simpa [attempt,can] using hit
  rw [← eq]
  exact contract_exact ((gate_exact q center anchor).mp can)

#print axioms round_violation
#print axioms contract_exact
#print axioms attempt_exact

end DominantCut
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
