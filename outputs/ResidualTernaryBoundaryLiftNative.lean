import ResidualTernaryBoundaryLift
import ResidualJointParityTripleProfileNative

namespace CanonicalResidual.TernaryMixedRelation.Lift

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineScopedShortening (labels)
open TernaryMixedRelation (pointOf encPoint encTable)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents

open TripleProfile (Model)

abbrev Naming := TripleProfile.Ports × (Nat × Nat)

set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def nameAt (w : Naming) (i : Slot) : Nat :=
  if i = 0 then w.1.1 else if i = 1 then w.1.2.1 else if i = 2 then w.1.2.2
  else if i = 3 then w.2.1 else w.2.2

def translate (w : Naming) (f : Template) : State :=
  (f.1.map fun e => ⟨e.vars.map (nameAt w),e.rhs⟩,
    f.2.map fun r => r.map fun l => (nameAt w l.1,l.2))

def compile (w : Naming) (t : Table) : Nat × State :=
  match TripleProfile.compile w.1 t with
  | some s => (0,s)
  | none => let f := fallback (mask t); (f.1,translate w f.2)

theorem nameAt_read (w : Naming) (a : Nat → Bool) :
    a ∘ nameAt w = assignment (pointOf w.1 a) (a w.2.1) (a w.2.2) := by
  funext i
  fin_cases i <;> rfl

theorem translate_exact (w : Naming) (f : Template) (a : Nat → Bool) :
    Model (translate w f) a ↔ f.1.Holds (a ∘ nameAt w) ∧ f.2.eval (a ∘ nameAt w) = true := by
  have aff : (translate w f).1.Holds a ↔ f.1.Holds (a ∘ nameAt w) := by
    simp only [translate,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,List.map_map]
  have ord : (translate w f).2.eval a = true ↔ f.2.eval (a ∘ nameAt w) = true := by
    have row (r : Clause Slot) : Clause.eval a (r.map fun l => (nameAt w l.1,l.2)) =
        r.eval (a ∘ nameAt w) := by
      induction r with
      | nil => rfl
      | cons l r ih => simp only [List.map_cons,Clause.eval_cons,Literal.eval,Function.comp_apply,ih]
    have rows (l : CNF Slot) : CNF.eval a (l.map fun r => r.map fun l => (nameAt w l.1,l.2)) =
        l.eval (a ∘ nameAt w) := by
      induction l with
      | nil => rfl
      | cons r l ih => simp only [List.map_cons,CNF.eval_cons,row,ih]
    change CNF.eval a (f.2.map fun r => r.map fun l => (nameAt w l.1,l.2)) = true ↔ _
    rw [rows]
  exact and_congr aff ord

theorem compile_forward (w : Naming) (t : Table) (a : Nat → Bool)
    (hit : Model (compile w t).2 a) : t.contains (pointOf w.1 a) = true := by
  cases h : TripleProfile.compile w.1 t with
  | some s =>
    exact (TripleProfile.compile_exact h a).mp (by simpa only [compile,h] using hit)
  | none =>
    have lifted : Model (translate w (fallback (mask t)).2) a := by simpa only [compile,h] using hit
    have yes := (translate_exact w _ a).mp lifted
    rw [nameAt_read] at yes
    exact (fallback_exact t _).mpr ⟨_,_,yes⟩

/-- The only writable names are the two supplied private slots. -/
theorem compile_lift (w : Naming) (t : Table) (a : Nat → Bool)
    (apart : w.2.1 ≠ w.2.2) (priv₁ : w.2.1 ∉ labels w.1) (priv₂ : w.2.2 ∉ labels w.1)
    (hit : t.contains (pointOf w.1 a) = true) :
    ∃ b, Model (compile w t).2 b ∧ ∀ i,i ≠ w.2.1 → i ≠ w.2.2 → b i = a i := by
  cases h : TripleProfile.compile w.1 t with
  | some s =>
    exact ⟨a,by simpa only [compile,h] using (TripleProfile.compile_exact h a).mpr hit,fun _ _ _ => rfl⟩
  | none =>
    obtain ⟨x,y,model⟩ := (fallback_exact t _).mp hit
    let b (i : Nat) : Bool := if i = w.2.1 then x else if i = w.2.2 then y else a i
    have same (i : Nat) (h₁ : i ≠ w.2.1) (h₂ : i ≠ w.2.2) : b i = a i := by simp [b,h₁,h₂]
    have retained (i : Nat) (member : i ∈ labels w.1) : b i = a i := by
      exact same i (fun eq => priv₁ (eq ▸ member)) (fun eq => priv₂ (eq ▸ member))
    have ports : pointOf w.1 b = pointOf w.1 a := by
      unfold pointOf
      rw [retained _ (by simp [labels]),retained _ (by simp [labels]),retained _ (by simp [labels])]
    refine ⟨b,?_ ,same⟩
    rw [compile,h]
    apply (translate_exact w _ b).mpr
    rw [nameAt_read,ports,show b w.2.1 = x by simp [b],show b w.2.2 = y by simp [b,Ne.symm apart]]
    exact model

theorem compile_shape (w : Naming) (t : Table) :
    (compile w t).1 ≤ 2 ∧ ∀ r ∈ (compile w t).2.2,r.length ≤ 2 := by
  cases h : TripleProfile.compile w.1 t with
  | some s =>
    refine ⟨by simp [compile,h],?_⟩
    intro r hr
    exact ((TripleProfile.compile_shape h).2.2 r (by simpa only [compile,h] using hr)).1
  | none =>
    obtain ⟨bound,_,small⟩ := fallback_shape (mask t)
    refine ⟨by simpa only [compile,h] using bound,?_⟩
    intro r hr
    simp only [compile,h,translate] at hr
    obtain ⟨row,used,rfl⟩ := List.mem_map.mp hr
    simpa only [List.length_map] using (small row used).1

abbrev encNaming := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encNat)
abbrev encMixed := encPair XORSAT.encoding encCNF

private abbrev I := encFinEnum Slot
private abbrev E := encAffineEquation I
private abbrev L := encPair I encBool
private abbrev R := encList L
private abbrev T := encPair (encList E) (encList R)
private abbrev U := encPair encNaming I
private abbrev W := encPair encNaming T
private abbrev P := encPair encNat (encPair encNat encNat)
private abbrev In := encPair encNaming encTable

private theorem mask_poly : ComputableInPolyTime mask encTable
    (encPair (encPair encPoint encPoint) (encPair encBool encBool)) := by
  let gets (p : Point) := contains (id' (encIn := encTable)) (const (encOut := encPoint) p)
  exact ((gets (false,false,false)).prod ((gets (false,false,true)).prod
    (gets (false,true,false)))).prod ((gets (false,true,true)).prod
    ((gets (true,false,false)).prod (gets (true,false,true)))) |>.prod
    ((gets (true,true,false)).prod (gets (true,true,true)))

private theorem nameAt_poly : ComputableInPolyTime (fun q : Naming × Slot => nameAt q.1 q.2) U encNat := by
  let w := fst encNaming I
  let i := snd encNaming I
  let eq (v : Slot) := decide_eq' i (const (encOut := I) v)
  let dispatch := (eq 0).ite w.fst'.fst' ((eq 1).ite w.fst'.snd'.fst'
    ((eq 2).ite w.fst'.snd'.snd' ((eq 3).ite w.snd'.fst' w.snd'.snd')))
  exact dispatch.of_enc_eq (fun p => by simp [nameAt])

theorem translate_poly :
    ComputableInPolyTime (fun q : Naming × Template => translate q.1 q.2) W encMixed := by
  let w := fst encNaming T
  let f := snd encNaming T
  let r := snd W E
  let names := encAffineEquation_vars_polyTime I r
  let rhs := encAffineEquation_rhs_polyTime I r
  let renameEq := encAffineEquation_mk_polyTime encNat
    (mapWithInput (f := fun (q : (Naming × Template) × AffineEquation Slot) i => nameAt q.1.1 i) names
      (nameAt_poly.comp ((fst (encPair W E) I).fst'.fst'.prod (snd (encPair W E) I)))) rhs
  let es := mapWithInput (f := fun (q : Naming × Template) e =>
    (⟨e.vars.map (nameAt q.1),e.rhs⟩ : AffineEquation Nat)) f.fst' renameEq
  let src := snd W R
  let lit := snd (encPair W R) L
  let renameLit := (nameAt_poly.comp ((fst (encPair W R) L).fst'.fst'.prod lit.fst')).prod lit.snd'
  let renameRow := mapWithInput (f := fun (q : (Naming × Template) × Clause Slot) (l : Literal Slot) => (nameAt q.1.1 l.1,l.2))
    src renameLit
  let cnf := mapWithInput (f := fun (q : Naming × Template) c => c.map fun l => (nameAt q.1 l.1,l.2))
    f.snd' renameRow
  exact es.prod cnf

theorem compile_poly :
    ComputableInPolyTime (fun q : Naming × Table => compile q.1 q.2) In (encPair encUnary encMixed) := by
  let n := fst encNaming encTable
  let t := snd encNaming encTable
  let prior := TripleProfile.compile_poly.comp (n.fst'.prod t)
  let fixed := (of_finite (encOut := encPair encUnary T) fallback).comp (mask_poly.comp t)
  let lift := fixed.fst'.prod (translate_poly.comp (n.prod fixed.snd'))
  let direct : ComputableInPolyTime (fun p : (Naming × Table) × State => (0,p.2))
      (encPair In encMixed) (encPair encUnary encMixed) :=
    (const (encOut := encUnary) 0).prod (snd In encMixed)
  exact (optionElimWithInput (encB := encMixed) (body := fun _ s => (0,s)) prior lift direct).of_enc_eq
    (fun q => by cases h : TripleProfile.compile q.1.1 q.2 <;> simp [compile,Function.comp_def,h])

#print axioms compile_forward
#print axioms compile_lift
#print axioms compile_shape
#print axioms compile_poly

end CanonicalResidual.TernaryMixedRelation.Lift
