import ResidualUnitBankAdaptiveSharedGateMajorityPocketPairCofactor

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit)

set_option maxHeartbeats 680000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev N := encNat
private abbrev P := encPair L L
private abbrev Ps := encList P
private abbrev T := encPair L (encPair L L)

theorem key_poly : ComputableInPolyTime (fun p : Pair => key p.1 p.2) P P := by
  let l := fst L L
  let r := snd L L
  have test := bool_or' (binary_lt' l.fst' r.fst')
    (bool_and' (beq l.fst' r.fst') (bool_or' (bool_not.comp l.snd') r.snd'))
  exact test.ite id' (r.prod l)

private theorem pins_poly : ComputableInPolyTime pins P R := by
  have flip : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact cons' (flip.comp (fst L L)) (cons' (flip.comp (snd L L)) (const []))

theorem cofactor_poly : ComputableInPolyTime (fun p : CNF Nat × Pair => cofactor p.1 p.2) (encPair C P) C :=
  SemanticSupport.FloodClosure.restrictList_poly.comp ((fst C P).prod (pins_poly.comp (snd C P)))

theorem rejects_poly : ComputableInPolyTime (fun p : CNF Nat × Pair => rejects p.1 p.2) (encPair C P) B := by
  have short : ComputableInPolyTime CrossDenials.smallRows C C := filter (unary_le' (length_list L) (const 2))
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp
    (short.comp (Shortening.close_poly.comp cofactor_poly)))

private abbrev Three := Lit × Lit × Lit

private theorem read_poly (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L := by
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))

private theorem triple_poly : ComputableInPolyTime
    (fun r : Clause Nat => (r.getD 0 (0,false),r.getD 1 (0,false),r.getD 2 (0,false))) R T :=
  (read_poly 0).prod ((read_poly 1).prod (read_poly 2))

private theorem exactlyThree_poly : ComputableInPolyTime (fun r : Clause Nat => r.length == 3) R B :=
  beq (length_list L) (const (encOut := encUnary) 3)

theorem pairs_poly : ComputableInPolyTime pairs R Ps := by
  let a := fst L (encPair L L)
  let b := (snd L (encPair L L)).fst'
  let c := (snd L (encPair L L)).snd'
  have ab := key_poly.comp (a.prod b)
  have ac := key_poly.comp (a.prod c)
  have bc := key_poly.comp (b.prod c)
  have read := cons' ab (cons' ac (cons' bc (const [])))
  apply (exactlyThree_poly.ite (read.comp triple_poly) (const [])).of_enc_eq
  intro r
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> rfl

theorem candidates_poly : ComputableInPolyTime candidates C Ps := by
  have built := flatMapWithInput (f := fun (_ : CNF Nat) r => pairs r) id' (pairs_poly.comp (snd C R))
  exact (AutarkyProfile.dedup_poly P).comp built

theorem learned_poly : ComputableInPolyTime learned C Ps :=
  filterWithInput (test := rejects) candidates_poly rejects_poly

theorem cut_poly : ComputableInPolyTime (fun p : List Pair × Clause Nat => cut p.1 p.2) (encPair Ps R) R := by
  let t := snd Ps T
  let pool := fst Ps T
  let a := t.fst'
  let b := t.snd'.fst'
  let c := t.snd'.snd'
  have ab := contains pool (key_poly.comp (a.prod b))
  have ac := contains pool (key_poly.comp (a.prod c))
  have bc := contains pool (key_poly.comp (b.prod c))
  have keepAB := cons' a (cons' b (const []))
  have keepAC := cons' a (cons' c (const []))
  have keepBC := cons' b (cons' c (const []))
  have keepAll := cons' a (cons' b (cons' c (const [])))
  let row := snd Ps R
  have choose := ab.ite keepAB (ac.ite keepAC (bc.ite keepBC keepAll))
  have args := (fst Ps R).prod (triple_poly.comp row)
  apply ((exactlyThree_poly.comp row).ite (choose.comp args) row).of_enc_eq
  rintro ⟨p,_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩⟩ <;> rfl

theorem step_poly : ComputableInPolyTime step C C := by
  let frame := encPair C Ps
  have prepare := (id' (encIn := C)).prod learned_poly
  have fill := mapWithInput (f := fun (p : CNF Nat × List Pair) r => cut p.2 r) (fst C Ps)
    (cut_poly.comp ((fst frame R).snd'.prod (snd frame R)))
  exact fill.comp prepare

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

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (Shortening.run_poly.comp close_poly) Shortening.run_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor
