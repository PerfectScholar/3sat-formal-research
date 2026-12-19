import ResidualIncidenceNeighborhoodFixed
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.TwoTerminal.IncidencePadding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.FourLiteralCollapse
open ThreeBoundaryPadding (label next)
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
  apply (binary_add' (binary_mul' (const 256) id') (const 6)).of_enc_eq
  intro p
  have eq : source p = 256*p+6 := by
    simp [source,evenName,ThreeBoundaryPadding.source,label]
    omega
  exact congrArg encNat eq

private theorem connectors_poly (cap : Nat) : ComputableInPolyTime (ThreeBoundaryPadding.connectors cap) C (encList N) :=
  listAppend' ((map (binary_mul' (const 2) id')).comp (CNF.computableInPolyTime_distinctVars encNat))
    (const ((List.range (cap+3)).map ThreeBoundaryPadding.spare))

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

private theorem formerPlace_poly : ComputableInPolyTime (fun p : Tag × Nat => ThreeBoundaryPadding.place p.1 p.2) (encPair T N) N := by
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
  exact result.of_enc_eq (fun p => by simp [ThreeBoundaryPadding.place,Function.comp_apply])

private theorem place_poly : ComputableInPolyTime (fun p : Tag × Nat => place p.1 p.2) (encPair T N) N := by
  let tag := fst T N
  let k := snd T N
  have encodedSerial := binary_add' (binary_mul' (const 3) tag.fst') tag.snd'
  have offset := binary_add' (binary_mul' (const 64) encodedSerial) k
  have fallback := binary_add' (binary_mul' (const 64) k) (const 63)
  have small := binary_add' (binary_mul' (const 2) offset) (const 1)
  have large := binary_add' (binary_mul' (const 2) fallback) (const 1)
  have old := binary_mul' (const 2) formerPlace_poly
  have form := (binary_lt' k (const 9)).ite old ((binary_lt' k (const 21)).ite small large)
  exact form.of_enc_eq (fun p => by simp [place,serial,evenName])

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
    (const (encIn := T) (encOut := C) IncidenceCell.table) rewrite).of_enc_eq (fun _ => by unfold gadget; rfl)

theorem pad_poly (cap : Nat) : ComputableInPolyTime (pad cap) C C := by
  have literal : ComputableInPolyTime (fun l : Literal Nat => (source l.1,l.2)) L L :=
    (source_poly.comp (fst N B)).prod (snd N B)
  have main := map (map literal)
  have added := flatMapWithInput (f := fun (_ : CNF Nat) t => gadget t) (tags_poly cap)
    (gadget_poly.comp (snd C T))
  exact (listAppend' main added).of_enc_eq (fun _ => rfl)

abbrev Fixed := {f : CNF Nat // HornPair.LinearThree f ∧
  ∀ width cap : Nat, NeighborhoodBatch.run width cap f = f}

def encFixed : Fixed ↪ List Bool := (Function.Embedding.subtype _).trans C

def fixedSAT : Set Fixed := {f | f.1.Satisfiable}

def toFixed (frame : Nat) (f : CNF Nat) : Fixed :=
  ⟨pad frame (LinearEncoding.reduce f),pad_linear frame (LinearEncoding.reduce_linear f).1,
    fun width cap => neighborhood_fixed frame width cap _⟩

theorem toFixed_poly (frame : Nat) : ComputableInPolyTime (toFixed frame) C encFixed :=
  ((pad_poly frame).comp LinearEncoding.reduce_poly).of_enc_eq (fun _ => rfl)

theorem toFixed_correct (frame : Nat) (f : CNF Nat) : (toFixed frame f).1.Satisfiable ↔ f ∈ EUThreeSAT :=
  (pad_sat frame (LinearEncoding.reduce f)).trans (LinearEncoding.reduce_preserves f)

theorem fixed_hard (frame : Nat) : NPHard encFixed fixedSAT :=
  EUThreeSAT_npHard.trans ⟨toFixed frame,toFixed_poly frame,fun f => (toFixed_correct frame f).symm⟩

theorem fixed_complete (frame : Nat) : NPComplete encFixed fixedSAT := by
  have project : ComputableInPolyTime Subtype.val encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed C fixedSAT ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r hr => (p.2.1.1 r hr).1.le)).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,fixed_hard frame⟩

theorem P_eq_NP_of_fixed_solver (frame : Nat) (ask : Fixed → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ p, ask p = true ↔ p.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  (fixed_complete frame).P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.TwoTerminal.IncidencePadding
