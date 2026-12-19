import ResidualSameScopeAffineProjectionRealize
import ResidualSameScopePairAffineProjectionNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn Equations encEqn encSystem)

set_option maxRecDepth 11300
set_option maxHeartbeats 6100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev F := encPair B B
private abbrev M := encPair F F
private abbrev S := encPair encSystem encSystem

abbrev encoding := encList encSystem

private theorem row_poly :
    ComputableInPolyTime (fun q : Names × Bool => AffineEquation.mk q.1 q.2) (encPair V B) encEqn := by
  fun_prop

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) encEqn V :=
  encAffineEquation_vars_polyTime N id'

private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) encEqn B :=
  encAffineEquation_rhs_polyTime N id'

private theorem literal_poly (i : Nat) :
    ComputableInPolyTime (fun c : Clause Nat => c.getD i (0,false)) R L :=
  listGetDWithInput id' (const i) (0,false)

theorem make_poly : ComputableInPolyTime make R encSystem := by
  let l := literal_poly 0
  let r := literal_poly 1
  let s := literal_poly 2
  let lpair := cons' (const 0) (cons' l.fst' (const []))
  let rpair := cons' r.fst' (cons' s.fst' (const []))
  let spair := cons' (const 0) (cons' r.fst' (const []))
  let p := row_poly.comp (lpair.prod (bool_not.comp l.snd'))
  let q := row_poly.comp (rpair.prod (bool_xor.comp (r.snd'.prod s.snd')))
  let t := row_poly.comp (spair.prod (bool_not.comp r.snd'))
  exact cons' p (cons' q (cons' t (const [])))

private theorem entry_poly (i : Nat) :
    ComputableInPolyTime (fun d : Equations => d.getD i blank) encSystem encEqn :=
  listGetDWithInput id' (const i) blank

theorem guess_poly : ComputableInPolyTime guess encSystem R := by
  let l := entry_poly 0
  let r := entry_poly 1
  let s := entry_poly 2
  let first := listGetDWithInput (vars_poly.comp l) (const 1) 0
  let mid := listGetDWithInput (vars_poly.comp r) (const 0) 0
  let last := listGetDWithInput (vars_poly.comp r) (const 1) 0
  let sgn1 := bool_not.comp (rhs_poly.comp l)
  let sgn2 := bool_not.comp (rhs_poly.comp s)
  let sgn3 := bool_not.comp (bool_xor.comp ((rhs_poly.comp r).prod (rhs_poly.comp s)))
  exact cons' (first.prod sgn1) (cons' (mid.prod sgn2) (cons' (last.prod sgn3) (const [])))

theorem nonzero_poly : ComputableInPolyTime nonzero R B :=
  allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.1 != 0) (id' (encIn := R))
    (bool_not.comp (beq (snd R L).fst' (const 0)))

theorem readRow_poly : ComputableInPolyTime readRow encSystem R := by
  let ready := nonzero_poly.comp guess_poly
  let checks := beq (make_poly.comp guess_poly) id'
  exact (bool_and' ready checks).ite guess_poly (const [])

theorem decode_poly : ComputableInPolyTime decode encoding C := map readRow_poly

private theorem renumber_poly : ComputableInPolyTime renumber L L :=
  (binary_add' (fst N B) (const 1)).prod (snd N B)

theorem shift_poly : ComputableInPolyTime shift C C := map (map renumber_poly)

theorem encode_poly : ComputableInPolyTime encode C encoding := (map make_poly).comp shift_poly

theorem normalize_poly : ComputableInPolyTime normalize C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite id' (const PairEraseSemantic.emptyCube)

theorem reduce_poly : ComputableInPolyTime reduce C encoding := encode_poly.comp normalize_poly

private theorem signedMask_poly :
    ComputableInPolyTime (fun p : Bool × Bool => signedMask p.1 p.2) F M := by
  let p := fst B B
  let q := snd B B
  have calcGate (f g : (Bool × Bool) → Bool) (hf : ComputableInPolyTime f F B)
      (hg : ComputableInPolyTime g F B) :
      ComputableInPolyTime (fun x => nae false (f x) (g x)) F B :=
    (bool_or' hf (bool_xor.comp (hf.prod hg))).of_enc_eq (fun _ => by simp [nae])
  let np := bool_not.comp p
  let nq := bool_not.comp q
  exact ((calcGate _ _ p q).prod (calcGate _ _ np nq)).prod
    ((calcGate _ _ p nq).prod (calcGate _ _ np q))

theorem compiled_poly : ComputableInPolyTime compiled R S := by
  let l := literal_poly 0
  let r := literal_poly 1
  let s := literal_poly 2
  let ports := ((const (0 : Nat) (encOut := N)).prod l.fst').prod (r.fst'.prod s.fst')
  let a := signedMask_poly.comp ((const false (encOut := B)).prod (bool_not.comp l.snd'))
  let b := signedMask_poly.comp (r.snd'.prod s.snd')
  exact compile_poly.comp (ports.prod (a.prod b))

theorem compileFamily_poly : ComputableInPolyTime compileFamily C encoding :=
  (map ((snd encSystem encSystem).comp compiled_poly)).comp shift_poly

theorem family_np_complete : NPComplete encoding language := by
  have lower : PolyTimeReducible C encoding EUThreeSAT language :=
    ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩
  have upper : PolyTimeReducible encoding C language EUThreeSAT :=
    ⟨decode,decode_poly,decode_language⟩
  exact ⟨upper.mem_NP EUThreeSAT_npComplete.1,EUThreeSAT_npHard.trans lower⟩

theorem P_eq_NP_of_legal_solver (ask : Denials → Bool)
    (time : ComputableInPolyTime ask encoding B)
    (correct : ∀ ds,Legal ds → (ask ds = true ↔ Sat ds))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨ask ∘ reduce,time.comp reduce_poly,fun f => ?_⟩
  have good : Legal (reduce f) := encode_legal (normalize_shape f)
  exact ((correct _ good).trans ((and_iff_right good).symm.trans (reduce_exact f))).symm

theorem P_eq_NP_of_literal_compiled_solver (ask : Denials → Bool)
    (time : ComputableInPolyTime ask encoding B)
    (correct : ∀ f,f.IsExactThreeDistinct → (ask (compileFamily f) = true ↔ Sat (compileFamily f)))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨ask ∘ compileFamily ∘ normalize,
    time.comp (compileFamily_poly.comp normalize_poly),fun f => ?_⟩
  have good := normalize_shape f
  exact ((correct _ good).trans ((compileFamily_exact good).trans
    ((encode_sat good).trans (normalize_exact f)))).symm

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

