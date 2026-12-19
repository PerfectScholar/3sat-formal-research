import ResidualContextGroundSharedPruning
import ResidualTernaryAuxiliaryLower

/-! All affine denials of a ternary clause have one of the eight tested parity witnesses. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune

open Cslib.Logic.PL Cslib.Complexity TernaryMixedRelation
open PhaseJoin BinaryTorsoPath
open PinSummary.ExteriorScope
open TernaryMixedRelation.Auxiliary (addThree affine_closed)

set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

private abbrev nilPoint : Point := (false,false,false)
private abbrev p1 : Point := (false,false,true)
private abbrev p2 : Point := (false,true,false)
private abbrev p3 : Point := (false,true,true)
private abbrev p4 : Point := (true,false,false)
private abbrev p5 : Point := (true,false,true)
private abbrev p6 : Point := (true,true,false)
private abbrev p7 : Point := (true,true,true)

private def masks : List Point := [p1,p2,p3,p4,p5,p6,p7]

private def dotMask (m p : Point) : Bool :=
  (m.1 && p.1) + ((m.2.1 && p.2.1) + (m.2.2 && p.2.2))

private def values (a b c d e f g : Bool) : Relation
  | (false,false,false) => false
  | (false,false,true) => a
  | (false,true,false) => b
  | (false,true,true) => c
  | (true,false,false) => d
  | (true,false,true) => e
  | (true,true,false) => f
  | (true,true,true) => g

private theorem mask_from_lines (a b c d e f g : Bool) :
    (a && b && c) = false → (a && d && e) = false → (a && f && g) = false →
    (b && d && f) = false → (b && e && g) = false → (c && d && g) = false →
    (c && e && f) = false →
    (masks.any fun m => masks.all fun p => !(values a b c d e f g p) || dotMask m p) = true := by
  revert a b c d e f g
  decide +kernel

private theorem separates_origin (rel : Relation) (missing : rel nilPoint = false)
    (closed : ∀ p q r, rel p = true → rel q = true → rel r = true →
      rel (TernaryMixedRelation.combine p q r) = true) :
    ∃ m : Point, ∀ p, rel p = true → dotMask m p = true := by
  have line (p q r : Point) (sums : TernaryMixedRelation.combine p q r = nilPoint) :
      (rel p && rel q && rel r) = false := by
    cases hp : rel p <;> cases hq : rel q <;> cases hr : rel r <;> try rfl
    have h := closed p q r hp hq hr
    rw [sums,missing] at h
    contradiction
  have table (p : Point) : values (rel p1) (rel p2) (rel p3) (rel p4) (rel p5) (rel p6) (rel p7) p = rel p := by
    rcases p with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> first | rfl | exact missing.symm
  have found := mask_from_lines _ _ _ _ _ _ _ (line p1 p2 p3 rfl) (line p1 p4 p5 rfl)
    (line p1 p6 p7 rfl) (line p2 p4 p6 rfl) (line p2 p5 p7 rfl) (line p3 p4 p7 rfl) (line p3 p5 p6 rfl)
  obtain ⟨m,_,good⟩ := List.any_eq_true.mp found
  refine ⟨m,fun p hp => ?_⟩
  have present : p ∈ masks := by
    have separate : ∀ q : Point, q = nilPoint ∨ q ∈ masks := by decide +kernel
    rcases separate p with rfl | used
    · rw [missing] at hp
      contradiction
    · exact used
  have bit := List.all_eq_true.mp good p present
  simpa only [table,hp,Bool.not_true,Bool.false_or] using bit

private def truthPoint (a : Nat → Bool) (x y z : Literal Nat) : Point := (x.eval a,y.eval a,z.eval a)

private theorem literal_combine (l : Literal Nat) (a b c : Nat → Bool) :
    l.eval (addThree a b c) = Bool.xor (Bool.xor (l.eval a) (l.eval b)) (l.eval c) := by
  rcases l with ⟨v,s⟩
  simp only [Literal.eval,addThree,Bool.add_eq_xor]
  cases s <;> cases a v <;> cases b v <;> cases c v <;> rfl

private theorem truth_combine (a b c : Nat → Bool) (x y z : Literal Nat) :
    truthPoint (addThree a b c) x y z =
      TernaryMixedRelation.combine (truthPoint a x y z) (truthPoint b x y z) (truthPoint c x y z) := by
  simp only [truthPoint,TernaryMixedRelation.combine,literal_combine]

private def maskRow (m : Point) (x y z : Literal Nat) : Clause Nat :=
  (if m.1 then [x] else []) ++ (if m.2.1 then [y] else []) ++ (if m.2.2 then [z] else [])

private theorem mask_subrow (m : Point) (x y z : Literal Nat) :
    maskRow m x y z ∈ subrows [x,y,z] := by
  rcases m with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [maskRow,subrows,shortSubrows,slot]

private theorem mask_evaluation (m : Point) (a : Nat → Bool) (x y z : Literal Nat) :
    dotMask m (truthPoint a x y z) = ((maskRow m x y z).map (fun l => l.eval a)).sum := by
  rcases m with ⟨i,j,k⟩
  generalize ex : x.eval a = ox
  generalize ey : y.eval a = oy
  generalize ez : z.eval a = oz
  cases i <;> cases j <;> cases k <;>
    simp [maskRow,dotMask,truthPoint,ex,ey,ez,Bool.add_eq_xor,Bool.zero_eq_false]

theorem separation_exact (t : Clause Nat) (a : Nat → Bool) :
    (separation t).Holds a ↔ (t.map fun l => l.eval a).sum = true := by
  have bit (l : Literal Nat) : l.eval a = a l.1 + !l.2 := by
    rcases l with ⟨v,s⟩
    simp only [Literal.eval]
    cases s <;> cases a v <;> rfl
  have all : (t.map fun l => l.eval a) = t.map (fun l => a l.1 + !l.2) :=
    List.map_congr_left fun l _ => bit l
  change ((t.map Prod.fst).map a).sum = !((t.map fun l => !l.2).sum) ↔ (t.map fun l => l.eval a).sum = true
  rw [all,List.sum_map_add,List.map_map]
  change (t.map (fun l => a l.1)).sum = !((t.map fun l => !l.2).sum) ↔
    (t.map (fun l => a l.1)).sum + (t.map fun l => !l.2).sum = true
  generalize (t.map (fun l => a l.1)).sum = x
  generalize (t.map fun l => !l.2).sum = y
  cases x <;> cases y <;> decide

theorem affine_ternary_separation (es : XORSAT.System) (r : Clause Nat) (wide : ternary r = true) :
    (∀ a, es.Holds a → r.eval a = true) ↔
      ∃ t ∈ subrows r, ∀ a, es.Holds a → (separation t).Holds a := by
  refine ⟨?_,fun ⟨t,used,force⟩ a model => separation_implies (subrow wide used) (force a model)⟩
  intro entails
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  all_goals simp [ternary] at wide
  subst tail
  classical
  let present (p : Point) := ∃ a : Nat → Bool, es.Holds a ∧ truthPoint a x y z = p
  let rel (p : Point) := Decidable.decide (present p)
  have sat (p : Point) : rel p = true ↔ present p := decide_eq_true_iff
  have absent : rel nilPoint = false := by
    apply Bool.eq_false_iff.mpr
    intro bit
    obtain ⟨a,model,eq⟩ := (sat _).mp bit
    have yes := entails a model
    change (x.eval a,y.eval a,z.eval a) = (false,false,false) at eq
    simp only [Prod.mk.injEq] at eq
    simp only [Clause.eval_cons,Clause.eval_nil,eq.1,eq.2.1,eq.2.2,Bool.false_or] at yes
    contradiction
  have closed (p q r : Point) (hp : rel p = true) (hq : rel q = true) (hr : rel r = true) :
      rel (TernaryMixedRelation.combine p q r) = true := by
    obtain ⟨a,ma,ha⟩ := (sat _).mp hp
    obtain ⟨b,mb,hb⟩ := (sat _).mp hq
    obtain ⟨c,mc,hc⟩ := (sat _).mp hr
    exact (sat _).mpr ⟨addThree a b c,affine_closed es ma mb mc,by rw [truth_combine,ha,hb,hc]⟩
  obtain ⟨m,force⟩ := separates_origin rel absent closed
  refine ⟨maskRow m x y z,mask_subrow m x y z,fun a model => (separation_exact _ a).mpr ?_⟩
  rw [← mask_evaluation]
  exact force _ ((sat _).mpr ⟨a,model,rfl⟩)

theorem affine_plan_entailment (s : Mixed) (r : Clause Nat) :
    r ∈ affinePlan s ↔ r ∈ s.2 ∧ ternary r = true ∧
      ∀ a, (ContextGround.ambient s).Holds a → r.eval a = true := by
  rw [affine_plan_exact]
  exact and_congr_right fun _ => and_congr_right fun wide =>
    (affine_ternary_separation (ContextGround.ambient s) r wide).symm

theorem remove_exact (s : Mixed) (r : Clause Nat) (used : r ∈ s.2) (wide : ternary r = true) :
    remove (affinePlan s,GuardImplicationTable.build (Relaxation.binaryQuery s)) r = true ↔
      (∀ a, (ContextGround.ambient s).Holds a → r.eval a = true) ∨
      (∀ a, (Relaxation.binaryQuery s).eval a = true → r.eval a = true) := by
  simp only [remove,wide,Bool.true_and,Bool.or_eq_true_iff,List.contains_iff_mem,affine_plan_entailment,
    used,true_and,binary_rejects_exact s r wide]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune
