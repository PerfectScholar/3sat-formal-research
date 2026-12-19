import ResidualUnitBankAdaptiveSharedGateMajorityPocketTernaryShortening

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)

set_option maxHeartbeats 680000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev N := encNat
private abbrev K := encList N
private abbrev S := encPair C (encPair K K)
private abbrev W := encPair S K
private abbrev TripleInput := CNF Nat × Lit × Lit × Lit
private abbrev T := encPair C (encPair L (encPair L L))

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem single_poly : ComputableInPolyTime (fun p : TripleInput => single p.1 p.2.1 p.2.2.1 p.2.2.2) T B := by
  let t := snd C (encPair L (encPair L L))
  have wrap : ComputableInPolyTime (fun l : Lit => [l]) L R := cons' id' (const [])
  have left := wrap.comp (negate_poly.comp t.fst')
  have right := wrap.comp (negate_poly.comp t.snd'.fst')
  have only := wrap.comp t.snd'.snd'
  have formula := listAppend' (fst C (encPair L (encPair L L))) (cons' left (cons' right (cons' only (const []))))
  apply (TwoSAT.computableInPolyTime_solve.comp formula).of_enc_eq
  intro p
  simp [single,BatchBinary.pairPossible]

theorem cut_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => cut p.1 p.2) (encPair C R) R := by
  let base := fst C (encPair L (encPair L L))
  let t := snd C (encPair L (encPair L L))
  let a := t.fst'
  let b := t.snd'.fst'
  let c := t.snd'.snd'
  have ac := single_poly.comp (base.prod (a.prod (c.prod b)))
  have bc := single_poly.comp (base.prod (b.prod (c.prod a)))
  have keepAB := cons' a (cons' b (const []))
  have keepAC := cons' a (cons' c (const []))
  have keepBC := cons' b (cons' c (const []))
  have keepAll := cons' a (cons' b (cons' c (const [])))
  have choose := single_poly.ite (ac.ite (bc.ite keepAll keepBC) keepAC) keepAB
  have read (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L := by
    simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))
  let row := snd C R
  have parse := (fst C R).prod (((read 0).comp row).prod (((read 1).comp row).prod ((read 2).comp row)))
  have three := beq ((length_list L).comp row) (const (encOut := encUnary) 3)
  apply (three.ite (choose.comp parse) row).of_enc_eq
  rintro ⟨f,_ | ⟨l,_ | ⟨r,_ | ⟨s,_ | ⟨t,tail⟩⟩⟩⟩⟩ <;> rfl

theorem step_poly : ComputableInPolyTime step C C := by
  have short : ComputableInPolyTime CrossDenials.smallRows C C :=
    filter (unary_le' (length_list L) (const 2))
  exact mapWithInput (f := fun f r => cut (CrossDenials.smallRows f) r) id'
    (cut_poly.comp ((short.comp (fst C R)).prod (snd C R)))

theorem step_bits (f : CNF Nat) : (C (step f)).length ≤ (C f).length :=
  length_encList_map_le R R (fun r _ => length_encList_sublist L (cut_sublist _ r))

theorem close_poly : ComputableInPolyTime close C C := by
  apply iterate (length_list R) id' step_poly PolyBounded.self
  intro f n allowed
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_bits _).trans (ih (Nat.le_of_succ_le allowed))

theorem guarded_poly : ComputableInPolyTime guarded W C :=
  close_poly.comp (listAppend' WidthGuard.frame_poly WidthGuard.guards_poly)

private theorem realize_poly : ComputableInPolyTime (fun p : Query × Names => realize p.1.1 p.1.2 p.2.contains)
    (encPair W K) S := by
  let ctx := encPair W K
  let plan := (fst W K).fst'
  let offered := (fst W K).snd'
  let saved := fst ctx N
  let v := snd ctx N
  have moved := bool_not.comp (beq (contains saved.snd' v) (contains saved.fst'.fst'.snd'.fst' v))
  have changes : ComputableInPolyTime (fun p : Query × Names => changed p.1.1.2.1 p.1.2 p.2.contains)
      ctx K := filterWithInput (test := fun (p : Query × Names) x => p.2.contains x != p.1.1.2.1.contains x)
        offered moved
  exact plan.fst'.prod (plan.snd'.fst'.prod (listAppend' plan.snd'.snd' changes))

theorem pickGuarded_poly : ComputableInPolyTime pickGuarded W (encOption S) := by
  let ctx := encPair W K
  have model : ComputableInPolyTime guardModel W K := BinaryFrameMonomials.center_poly.comp guarded_poly
  have allowed := bool_and' (ScopeProjection.width_poly.comp WidthGuard.frame_poly) (BinaryCells.binary_poly.comp guarded_poly)
  have value := contains (fst ctx N).snd' (snd ctx N)
  have checked := CNF.computableInPolyTime_eval (σ := fun (p : Query × Names) x => p.2.contains x)
    (guarded_poly.comp (fst W K)) value
  exact allowed.ite ((checked.ite ((optionSome S).comp realize_poly) (const none)).comp (id'.prod model)) (const none)

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (BinaryCells.outcome_poly.comp close_poly)
    (BinaryTorsoPath.Mixed.orElse_poly (Schedule.run_poly.comp close_poly) Schedule.run_poly)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening
