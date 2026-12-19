import ResidualAffinePhaseMaskGramSupport

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn encNames)

set_option maxHeartbeats 1400000

private abbrev T := encTable
private abbrev E := encEntry
private abbrev G := encSystem
private abbrev K := encEqn
private abbrev N := encNat
private abbrev Ns := encNames
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev P := BatchBinary.encRow
private abbrev Q := encPair T G
private abbrev D := encPair Q Ns

theorem names_poly : ComputableInPolyTime names T Ns := by
  have flat : ComputableInPolyTime (List.flatMap (Prod.fst : Entry → AffineRows.Equations)) T G := by
    apply ((flatten K).comp (map (fst G encIntBin))).of_enc_eq
    intro ts
    congr 1
  exact AffineRows.labels_poly.comp flat

theorem masked_poly : ComputableInPolyTime masked Q T := by
  have singleton := cons' ((snd T G).prod (const (1 : Int) (encOut := encIntBin))) (const ([] : Table))
  exact product_poly.comp ((fst T G).prod singleton)

theorem occurs_poly : ComputableInPolyTime occurs Q B :=
  (bool_not.comp (intBin_isZero.comp (energy_poly.comp masked_poly))).of_enc_eq (fun p => by simp [occurs])

theorem read_poly : ComputableInPolyTime (fun p : Pins × Nat => read p.1 p.2) (encPair P N) B := by
  let ctx := fst (encPair P N) L
  let t := snd (encPair P N) L
  have find := findWithInput (test := fun (p : Pins × Nat) l => l.1 == p.2) (fst P N)
    (beq t.fst' ctx.snd')
  have fallback := (snd P N).prod (const (encOut := B) false)
  exact (snd N B).comp (optionGetDWithInput find fallback)

theorem pins_poly : ComputableInPolyTime pins P G := map AffineClauseLearning.pin_poly

attribute [local irreducible] occurs pins in
theorem choose_poly : ComputableInPolyTime (fun p : ((Table × AffineRows.Equations) × Pins) × Nat =>
    choose p.1.1 p.1.2 p.2) (encPair (encPair Q P) N) P := by
  let ctx := fst (encPair Q P) N
  let v := snd (encPair Q P) N
  let no := cons' (v.prod (const (encOut := B) false)) ctx.snd'
  let yes := cons' (v.prod (const (encOut := B) true)) ctx.snd'
  have region := listAppend' (pins_poly.comp no) ctx.fst'.snd'
  have has := occurs_poly.comp (ctx.fst'.fst'.prod region)
  exact has.ite no yes

private theorem choose_growth (p : Table × AffineRows.Equations) (ps : Pins) (v : Nat) :
    (P (choose p ps v)).length ≤ (P ps).length + (4*(N v).length + 5) := by
  unfold choose
  dsimp only
  split <;> change (encList (encPair N B) ((v,_)::ps)).length ≤ _
  all_goals
    rw [encList_cons,List.length_append,length_frame,length_encPair]
    simp only [B,encBool_apply,List.length_cons,List.length_nil]
    rw [show (encList (encPair N B) ps).length = (P ps).length from rfl]
    omega

attribute [local irreducible] occurs choose in
theorem witness_poly : ComputableInPolyTime witness D (encOption P) := by
  let todo := snd Q Ns
  let ctx := fst (encPair D P) N
  have advance := choose_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair D P) N))
  have loop : ComputableInPolyTime (fun p : Search => p.2.foldl (choose p.1) []) D P := by
    refine foldlWithInput_of_bounded_growth (encA := N) (encL := Ns) (encB := P)
      (list := Prod.snd) (step := fun p : Search => choose p.1)
      (growth := fun p => 4*(D p).length + 5) (const ([] : Pins))
      ⟨todo,advance,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 5),?_⟩
    intro p ps v used
    have width : (N v).length ≤ (D p).length :=
      (length_le_encList_of_mem N used).trans (length_le_encPair_right Q Ns p)
    exact (choose_growth p.1 ps v).trans (by omega)
  exact (occurs_poly.comp (fst Q Ns)).ite ((optionSome P).comp loop) (const none)

attribute [local irreducible] occurs in
theorem escape_poly : ComputableInPolyTime escape Q (encOption K) := by
  let ctx := fst Q K
  let e := snd Q K
  have cut := (AffineWidthTwo.negate_poly.comp e)
  have one := cons' cut (const ([] : AffineRows.Equations))
  exact findWithInput (test := fun (p : Table × AffineRows.Equations) e => occurs (p.1,[AffineWidthTwo.negate e]))
    (snd T G) (occurs_poly.comp (ctx.fst'.prod one))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
