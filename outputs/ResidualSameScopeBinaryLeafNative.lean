import ResidualSameScopeBinaryLeafSolve
import ResidualSameScopeBinaryClosureNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev T := encPair V WS
private abbrev TS := encList T
private abbrev O := encOption B
private abbrev I := encPair TS T

theorem strip_poly : ComputableInPolyTime (fun q : Tables × Table => strip q.1 q.2) I TS := by
  let same := beq (snd I T) (fst I T).snd'
  exact filterWithInput (test := fun (q : Tables × Table) u => u != q.2) (fst TS T) (bool_not.comp same)

theorem sharedNames_poly : ComputableInPolyTime (fun q : Tables × Table => sharedNames q.1 q.2)
    I V := by
  let J := encPair I N
  let check := contains (snd J T).fst' (fst J T).snd'
  let used := anyWithInput (test := fun (q : (Tables × Table) × Nat) u => u.1.contains q.2) (fst I N).fst' check
  let names := (AutarkyProfile.dedup_poly N).comp (snd TS T).fst'
  exact filterWithInput (test := fun (q : Tables × Table) v => q.1.any (fun u => u.1.contains v)) names used

theorem anchored_poly : ComputableInPolyTime (fun q : Tables × Names => anchored q.1 q.2)
    (encPair TS V) B := by
  let J := encPair TS V
  let K := encPair J T
  let check := contains (fst K N).snd'.fst' (snd K N)
  let covers := allWithInput (test := fun (q : (Tables × Names) × Table) v => q.2.1.contains v)
    (fst J T).snd' check
  exact anyWithInput (test := fun (q : Tables × Names) u => q.2.all u.1.contains) (fst TS V) covers

theorem removable_poly : ComputableInPolyTime (fun q : Tables × Table => removable q.1 q.2) I B := by
  let side := snd TS V
  let disjoint := (listIsEmpty' N).comp side
  let small := unary_le' ((length_list N).comp side) (const 2)
  let has := bool_and' small anchored_poly
  let check := disjoint.ite (const true) has
  apply (check.comp ((fst TS T).prod sharedNames_poly)).of_enc_eq
  intro q
  simp only [removable,Function.comp_apply]
  cases (sharedNames q.1 q.2).isEmpty <;> rfl

theorem pick_poly : ComputableInPolyTime pick TS (encOption T) := by
  let wanted := removable_poly.comp (strip_poly.prod (snd TS T))
  exact findWithInput (test := fun (ts : Tables) t => removable (strip ts t) t) id' wanted

theorem prune_poly : ComputableInPolyTime prune TS TS :=
  optionElimWithInput (body := fun (ts : Tables) t => strip ts t) pick_poly id' strip_poly

theorem peel_bits_bound (ts : Tables) (i : Nat) :
    (TS (prune^[i] ts)).length ≤ (TS ts).length :=
  length_encList_sublist T (rounds_sublist ts i)

theorem peel_poly : ComputableInPolyTime peel TS TS :=
  iterate (length_list T) id' prune_poly PolyBounded.self (fun ts n _ => peel_bits_bound ts n)

theorem dead_poly : ComputableInPolyTime dead TS B :=
  anyWithInput (test := fun (_ : Tables) (t : Table) => t.2.isEmpty) (id' (encIn := TS))
    ((listIsEmpty' W).comp (snd TS T).snd')

attribute [local irreducible] peel dead solveClosed solvePrepared in
theorem solvePrepared_poly : ComputableInPolyTime solvePrepared TS O := by
  let ask := solveClosed_poly.comp peel_poly
  let yes := (optionSome B).comp (snd TS B)
  let fallback := optionElimWithInput (body := fun (_ : Tables) bit => some bit) ask solveClosed_poly yes
  apply (dead_poly.ite (const (some false)) fallback).of_enc_eq
  intro ts
  rw [solvePrepared]
  simp only [Function.comp_apply]
  cases dead ts <;> cases solveClosed (peel ts) <;> rfl

attribute [local irreducible] close tables solvePrepared run in
theorem run_poly : ComputableInPolyTime run C O := by
  let small := filterWidth
  let solve := solvePrepared_poly.comp (close_poly.comp tables_poly)
  exact (small.ite solve (const none)).of_enc_eq (fun f => by rw [run]; rfl)
where
  filterWidth : ComputableInPolyTime NAE.SharedSelectors.widthCheck C B :=
    allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3))
      (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 3))

theorem runRecovered_poly : ComputableInPolyTime runRecovered C O := by
  let ask := run_poly.comp (snd C C)
  exact (optionElimWithInput (body := fun (_ : CNF Nat) f => run f)
    SinglePivotSemantic.recover_poly (const none) ask).of_enc_eq (fun g => by
      simp only [runRecovered]
      cases SinglePivotSemantic.recover g <;> rfl)

end CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

