import ResidualBinaryTorsoScopedFlips

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.ScopedFlips

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Sc := encPair N E
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev W := encPair B (encPair B B)
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev A := encAffineEquation N
private abbrev K := XORSAT.encoding
private abbrev Q := encPair C E

set_option maxHeartbeats 520000

private theorem scope_poly : ComputableInPolyTime scopeAt R Sc := by
  have slot (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L := by
    rw [show (fun r : Clause Nat => r.getD i (0,false)) = fun r => r[i]?.getD (0,false)
      from funext fun _ => List.getD_eq_getElem?_getD]
    exact listGetDWithInput id' (const i) (0,false)
  exact (slot 0).fst'.prod ((slot 1).fst'.prod (slot 2).fst')

theorem scopeList_poly : ComputableInPolyTime scopeList C (encList Sc) :=
  (AutarkyProfile.dedup_poly Sc).comp (map scope_poly)

private theorem row_poly (w : Word) : ComputableInPolyTime (fun s => row s w) Sc R := by
  let a := fst N E
  let tail := snd N E
  exact cons' (a.prod (const (!w.1))) (cons' (tail.fst'.prod (const (!w.2.1)))
    (cons' (tail.snd'.prod (const (!w.2.2))) (const [])))

private theorem forbidden_poly (w : Word) :
    ComputableInPolyTime (fun v : CNF Nat × Scope => v.1.contains (row v.2 w)) (encPair C Sc) B := by
  let args := fst C R
  let candidate := snd (encPair C R) R
  have any := anyWithInput (test := fun (p : CNF Nat × Clause Nat) c => p.2 == c) args
    (beq (fst (encPair C R) R).snd' candidate)
  have member : ComputableInPolyTime (fun v : CNF Nat × Clause Nat => v.1.contains v.2) (encPair C R) B :=
    any.of_enc_eq (fun p => congrArg B (List.contains_eq_any_beq (l := p.1) (a := p.2)))
  exact member.comp ((fst C Sc).prod ((row_poly w).comp (snd C Sc)))

theorem table_poly : ComputableInPolyTime (fun v : CNF Nat × Scope => tableAt v.1 v.2) (encPair C Sc) T :=
  (((forbidden_poly (false,false,false)).prod (forbidden_poly (false,false,true))).prod
    ((forbidden_poly (false,true,false)).prod (forbidden_poly (false,true,true)))).prod
    (((forbidden_poly (true,false,false)).prod (forbidden_poly (true,false,true))).prod
      ((forbidden_poly (true,true,false)).prod (forbidden_poly (true,true,true))))

theorem normals_poly : ComputableInPolyTime normals T (encList W) := of_finite _

private theorem equation_poly : ComputableInPolyTime (fun p : Scope × Word => equation p.1 p.2) (encPair Sc W) A := by
  let scope := fst Sc W
  let mask := snd Sc W
  let empty := const ([] : List Nat) (encIn := encPair Sc W) (encOut := encList N)
  let xs := mask.fst'.ite (cons' scope.fst' empty) empty
  let ys := mask.snd'.fst'.ite (cons' scope.snd'.fst' empty) empty
  let zs := mask.snd'.snd'.ite (cons' scope.snd'.snd' empty) empty
  have pack : ComputableInPolyTime (fun p : List Nat × Bool => (⟨p.1,p.2⟩ : AffineEquation Nat))
      (encPair (encList N) B) A := by fun_prop
  exact pack.comp ((listAppend' (listAppend' xs ys) zs).prod (const false))

attribute [local irreducible] tableAt ComputableInPolyTime encPair encList in
theorem equations_poly : ComputableInPolyTime (fun p : CNF Nat × Scope => equations p.1 p.2) (encPair C Sc) K := by
  have choices := normals_poly.comp table_poly
  let args := fst (encPair C Sc) W
  let d := snd (encPair C Sc) W
  exact mapWithInput (f := fun (p : CNF Nat × Scope) d => equation p.2 d) choices
    (equation_poly.comp (args.snd'.prod d))

theorem compile_poly : ComputableInPolyTime compile C K :=
  flatMapWithInput (f := equations) scopeList_poly equations_poly

theorem width_poly : ComputableInPolyTime width C B := by
  have len := (length_list L).comp (snd C R)
  have check : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.2.length == 3) (encPair C R) B :=
    (decide_eq' len (const (encOut := encUnary) 3)).of_enc_eq
      (fun p => congrArg B (by by_cases h : p.2.length = 3 <;> simp [h]))
  exact allWithInput id' check

theorem pinRows_poly (d : Bits) : ComputableInPolyTime (pinRows · d) E K := by
  let out (b : Bool) := fun n : Nat => (⟨[n],b⟩ : AffineEquation Nat)
  have unit (b : Bool) : ComputableInPolyTime (out b) N A := by
    unfold out
    fun_prop
  exact cons' ((unit d.1).comp (fst N N)) (cons' ((unit d.2).comp (snd N N)) (const []))

private theorem constrained_poly (d : Bits) : ComputableInPolyTime
    (fun p : Pins × XORSAT.System => XORSAT.solve (pinRows p.1 d ++ p.2)) (encPair E K) B :=
  XORSAT.computableInPolyTime_solve.comp
    (listAppend' ((pinRows_poly d).comp (fst E K)) (snd E K))

attribute [local irreducible] compile width ComputableInPolyTime encPair encList in
theorem projected_poly (d : Bits) : ComputableInPolyTime (projected · d) Q B := by
  have ready : ComputableInPolyTime (fun p : Query => (p.2,compile p.1)) Q (encPair E K) :=
    (snd C E).prod (compile_poly.comp (fst C E))
  exact bool_and' (width_poly.comp (fst C E)) ((constrained_poly d).comp ready)

attribute [local irreducible] compile width ComputableInPolyTime encPair encList in
theorem full_poly : ComputableInPolyTime full Q B := by
  have ready : ComputableInPolyTime (fun p : Query => (p.2,compile p.1)) Q (encPair E K) :=
    (snd C E).prod (compile_poly.comp (fst C E))
  have solved := (bool_and' (constrained_poly (true,false)) (constrained_poly (false,true))).comp ready
  have guarded := (width_poly.comp (fst C E)).ite solved (const false)
  exact guarded.of_enc_eq fun p => by
    apply congrArg B
    cases h : width p.1 <;> simp [full,h]

theorem tryFull_poly : ComputableInPolyTime tryFull Q (encOption B) :=
  full_poly.ite (Early.phase_poly (false,false)) (const none)

end CanonicalResidual.BinaryTorsoPath.TwoCut.ScopedFlips
