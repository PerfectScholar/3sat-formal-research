import ResidualThreeBoundaryNeutralFixed
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.TwoTerminal.ThreeBoundaryPadding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.FourLiteralCollapse
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 1100000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encPair N N
private abbrev TS := encList T
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem source_poly : ComputableInPolyTime source N N := by
  apply (binary_add' (binary_mul' (const 128) id') (const 3)).of_enc_eq
  intro p
  simp [source,label,← Nat.mul_assoc]

private theorem connectors_poly (cap : Nat) : ComputableInPolyTime (connectors cap) C (encList N) :=
  listAppend' ((map (binary_mul' (const 2) id')).comp (CNF.computableInPolyTime_distinctVars encNat))
    (const ((List.range (cap+3)).map spare))

private theorem tags_poly (cap : Nat) : ComputableInPolyTime (tags cap) C TS := by
  have attach : ComputableInPolyTime (fun (s : Nat) => (List.range 3).map (s,·)) N TS :=
    mapWithInput (const (encIn := N) (encOut := encList N) (List.range 3))
      ((fst N N).prod (snd N N))
  exact flatMapWithInput (connectors_poly cap) (attach.comp (snd C N))

private theorem label_poly : ComputableInPolyTime (fun p : Nat × Nat => label p.1 p.2) T N := by
  let s := fst N N
  let k := snd N N
  have form := (binary_lt' k (const 3)).ite k (binary_add' (binary_mul' (const 64) s) k)
  exact form.of_enc_eq (fun p => by simp [label])

private theorem next_poly : ComputableInPolyTime next N N :=
  ((decide_eq' (id' (encIn := N)) (const 2)).ite (const 0) (binary_add' id' (const 1))).of_enc_eq
    (fun p => by simp [next])

private theorem place_poly : ComputableInPolyTime (fun p : Tag × Nat => place p.1 p.2) (encPair T N) N := by
  let g := fst T N
  let k := snd T N
  let s := g.fst'
  let j := g.snd'
  have a := label_poly.comp (s.prod j)
  have b := label_poly.comp (s.prod (binary_add' j (const 3)))
  have c := label_poly.comp (s.prod (binary_add' (next_poly.comp j) (const 3)))
  have base := binary_add' (binary_mul' (const 64) s) (binary_mul' (const 10) j)
  have small := binary_add' (binary_add' base k) (const 8)
  have large := binary_add' (binary_mul' (const 64) k) (const 63)
  have tail := (binary_lt' k (const 9)).ite small large
  have result := (decide_eq' k (const 0)).ite a
    ((decide_eq' k (const 2)).ite b ((decide_eq' k (const 8)).ite c tail))
  exact result.of_enc_eq (fun p => by simp [place,Function.comp_apply])

attribute [local irreducible] place in
private theorem gadget_poly : ComputableInPolyTime gadget T C := by
  let ctx := encPair T R
  let r := snd ctx L
  let label := place_poly.comp ((fst ctx L).fst'.prod r.fst')
  have render : ComputableInPolyTime (fun p : (Tag × Row) × Literal Nat => (place p.1.1 p.2.1,p.2.2))
      (encPair ctx L) L := label.prod r.snd'
  have rewrite := mapWithInput (f := fun (p : Tag × Row) (l : Literal Nat) => (place p.1 l.1,l.2))
    (snd T R) render
  exact (mapWithInput (f := fun (t : Tag) r => r.relabel (place t))
    (const (encIn := T) (encOut := C) ThreeBoundaryNeutral.table) rewrite).of_enc_eq (fun _ => by unfold gadget; rfl)

theorem pad_poly (cap : Nat) : ComputableInPolyTime (pad cap) C C := by
  have literal : ComputableInPolyTime (fun l : Literal Nat => (source l.1,l.2)) L L :=
    (source_poly.comp (fst N B)).prod (snd N B)
  have main := map (map literal)
  have added := flatMapWithInput (f := fun (_ : CNF Nat) t => gadget t) (tags_poly cap)
    (gadget_poly.comp (snd C T))
  exact (listAppend' main added).of_enc_eq (fun _ => rfl)

abbrev Fixed (cap : Nat) := {f : CNF Nat // HornPair.LinearThree f ∧ AutarkyProfile.prepare f = f ∧
  FourLiteralCollapse.pick f = none ∧ OneTerminalBatch.run cap f = f ∧ FreeBatch.run cap f = f}

def encFixed (cap : Nat) : Fixed cap ↪ List Bool := (Function.Embedding.subtype _).trans C

def fixedSAT (cap : Nat) : Set (Fixed cap) := {f | f.1.Satisfiable}

theorem four_stages_fixed {cap : Nat} (f : Fixed cap) :
    FourLiteralCollapse.reduce (AutarkyProfile.prepare (OneTerminalBatch.run cap (FreeBatch.run cap f.1))) = f.1 := by
  simp only [f.2.2.2.2.2,f.2.2.2.2.1,f.2.2.1,FourLiteralCollapse.reduce,f.2.2.2.1,Option.elim_none]

def toFixed (cap : Nat) (f : CNF Nat) : Fixed cap :=
  ⟨pad cap (LinearEncoding.reduce f),pad_linear cap (LinearEncoding.reduce_linear f).1,
    profile_fixed cap _,paired_fixed (LinearEncoding.reduce_linear f).1,one_boundary_fixed cap _,two_boundary_fixed cap _⟩

theorem toFixed_poly (cap : Nat) : ComputableInPolyTime (toFixed cap) C (encFixed cap) :=
  ((pad_poly cap).comp LinearEncoding.reduce_poly).of_enc_eq (fun _ => rfl)

theorem toFixed_correct (cap : Nat) (f : CNF Nat) : (toFixed cap f).1.Satisfiable ↔ f ∈ EUThreeSAT :=
  (pad_sat cap (LinearEncoding.reduce f)).trans (LinearEncoding.reduce_preserves f)

theorem fixed_hard (cap : Nat) : NPHard (encFixed cap) (fixedSAT cap) :=
  EUThreeSAT_npHard.trans ⟨toFixed cap,toFixed_poly cap,fun f => (toFixed_correct cap f).symm⟩

theorem fixed_complete (cap : Nat) : NPComplete (encFixed cap) (fixedSAT cap) := by
  have project : ComputableInPolyTime Subtype.val (encFixed cap) C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible (encFixed cap) C (fixedSAT cap) ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r hr => (p.2.1.1 r hr).1.le)).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,fixed_hard cap⟩

theorem P_eq_NP_of_fixed_solver (cap : Nat) (ask : Fixed cap → Bool)
    (native : ComputableInPolyTime ask (encFixed cap) encBool)
    (correct : ∀ p, ask p = true ↔ p.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  (fixed_complete cap).P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.TwoTerminal.ThreeBoundaryPadding
