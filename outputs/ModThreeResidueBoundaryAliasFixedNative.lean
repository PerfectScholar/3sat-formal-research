import ModThreeResidueBoundaryAliasFixedSizes

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1450000
set_option maxRecDepth 20500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev CE := encCell
private abbrev CS := encCells
private abbrev S := encState
private abbrev A := encPair CS CE
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R

theorem budget_poly : ComputableInPolyTime budget CS encUnary :=
  (length_list N).comp ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp labels_poly)

attribute [local irreducible] matched in
theorem productive_poly : ComputableInPolyTime productive CS B := by
  have hit : ComputableInPolyTime (fun q : List Cell × Cell => q.1.any (matched q.2)) A B :=
    anyWithInput (encIn := A) (encA := CE)
      (test := fun (q : List Cell × Cell) (c : Cell) => matched q.2 c)
      (fst CS CE) (matched_poly.comp ((fst A CE).snd'.prod (snd A CE)))
  have x : ComputableInPolyTime Cell.x CE N := by fun_prop
  have y : ComputableInPolyTime Cell.y CE N := by fun_prop
  have z : ComputableInPolyTime Cell.z CE N := by fun_prop
  let c := snd CS CE
  let xy := beq (x.comp c) (y.comp c)
  let xz := beq (x.comp c) (z.comp c)
  have check : ComputableInPolyTime (fun q : List Cell × Cell =>
      !(q.2.x == q.2.y && q.2.x == q.2.z) && q.1.any (matched q.2)) A B :=
    bool_and' (bool_not.comp (bool_and' xy xz)) hit
  exact anyWithInput (encIn := CS) (encA := CE)
    (test := fun (cs : List Cell) (c : Cell) =>
      !(c.x == c.y && c.x == c.z) && cs.any (matched c)) id' check

attribute [local irreducible] productive normalize in
theorem step_poly : ComputableInPolyTime step S S := by
  let rows := fst CS B
  let go := (normalize_poly.comp rows).prod (const (encOut := B) true)
  let stop := rows.prod (const (encOut := B) false)
  let inspect := (productive_poly.comp rows).ite go stop
  exact ((snd CS B).ite inspect stop).of_enc_eq (fun st => by
    cases h : st.2 <;> simp [step,h])

private def Bounded (cs : List Cell) (_ : Nat) (st : State) : Prop :=
  st.1.length = cs.length ∧ labels st.1 ⊆ labels cs

private theorem advance_bound {cs : List Cell} {i : Nat} {st : State}
    (h : Bounded cs i st) : Bounded cs (i+1) (step st) := by
  have spec := step_shape st
  exact ⟨spec.1.trans h.1,fun x hx => h.2 (spec.2 hx)⟩

theorem reachable_bits (cs : List Cell) (k : Nat) :
    (encState ((step^[k]) (cs,true))).length ≤ capacity cs := by
  have inv : Bounded cs k ((step^[k]) (cs,true)) := by
    induction k with
    | zero => exact ⟨rfl,fun _ h => h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_bound ih
  exact state_bits inv.1 inv.2

theorem saturate_poly : ComputableInPolyTime saturate CS CS := by
  have rounds : ComputableInPolyTime (fun cs : List Cell => (step^[budget cs]) (cs,true)) CS S :=
    iterate budget_poly (id'.prod (const (encOut := B) true)) step_poly
      capacity_polyBounded (fun cs i _ => reachable_bits cs i)
  exact (fst CS B).comp rounds

attribute [local irreducible] saturate emit decideBinary in
theorem finish_poly : ComputableInPolyTime finish CS (encOption B) := by
  have out : ComputableInPolyTime (fun cs : List Cell => (saturate cs).flatMap emit) CS C :=
    flatMapWithInput (encIn := CS) (encA := CE) (encB := R)
      (f := fun (_ : List Cell) c => emit c) saturate_poly (emit_poly.comp (snd CS CE))
  exact decide_binary_poly.comp out

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed
