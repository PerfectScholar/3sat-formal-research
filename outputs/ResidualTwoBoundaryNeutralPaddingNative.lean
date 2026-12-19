import ResidualTwoBoundaryNeutralFixed
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.FourLiteralCollapse
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 1100000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev SB := encPair N B
private abbrev T := encOption SB
private abbrev TS := encList T
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem source_poly : ComputableInPolyTime source N N :=
  binary_add' (binary_mul' (const 16) id') (const 1)

private theorem spokes_poly (cap : Nat) : ComputableInPolyTime (spokes cap) C (encList N) :=
  listAppend' ((map source_poly).comp (CNF.computableInPolyTime_distinctVars encNat))
    (const ((List.range (cap+2)).map spare))

private theorem tags_poly (cap : Nat) : ComputableInPolyTime (tags cap) C TS := by
  have t (b : Bool) := (optionSome SB).comp ((id' (encIn := N)).prod (const b))
  have attach : ComputableInPolyTime (fun (v : Nat) => [some (v,false),some (v,true)]) N TS :=
    cons' (t false) (cons' (t true) (const []))
  have rows := flatMapWithInput (f := fun (_ : CNF Nat) v => [some (v,false),some (v,true)])
    (spokes_poly cap) (attach.comp (snd C N))
  exact (cons' (const none) rows).of_enc_eq (fun _ => rfl)

private theorem hub_poly : ComputableInPolyTime hub B N :=
  id'.ite (const 3) (const 0)

private theorem ends_poly : ComputableInPolyTime ends T E := by
  let select := snd T SB
  have someCase := select.fst'.prod (hub_poly.comp select.snd')
  have result := optionElimWithInput (body := fun (_ : Tag) (p : Nat × Bool) => (p.1,hub p.2))
    id' (const (0,3)) someCase
  exact result.of_enc_eq (fun p => by cases p <;> rfl)

private theorem serial_poly : ComputableInPolyTime serial T N := by
  let select := snd T SB
  have unit := select.snd'.ite (const (encOut := N) 2) (const 1)
  have someCase := binary_add' (binary_mul' (const 2) select.fst') unit
  have result := optionElimWithInput (body := fun (_ : Tag) (p : Nat × Bool) => 2*p.1 + (if p.2 then 2 else 1))
    id' (const 0) someCase
  exact result.of_enc_eq (fun p => by cases p <;> rfl)

private theorem place_poly : ComputableInPolyTime (fun p : Tag × Nat => place p.1 p.2) (encPair T N) N := by
  let code := fst T N
  let value := snd T N
  let boundaries := ends_poly.comp code
  let idCode := serial_poly.comp code
  have privateSmall := binary_add' (binary_add' (binary_mul' (const 16) idCode) value) (const 4)
  have privateLarge := binary_add' (binary_mul' (const 16) value) (const 15)
  have rest := (binary_lt' value (const 9)).ite privateSmall privateLarge
  have piece := (decide_eq' value (const 0)).ite boundaries.fst' ((decide_eq' value (const 7)).ite boundaries.snd' rest)
  apply piece.of_enc_eq
  intro p
  by_cases zero : p.2 = 0 <;> by_cases seven : p.2 = 7 <;> by_cases small : p.2 < 9 <;>
    simp [place,Function.comp_apply,zero,seven,small]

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
    (const (encIn := T) (encOut := C) BalancedTable.table) rewrite).of_enc_eq (fun _ => by unfold gadget; rfl)

theorem pad_poly (cap : Nat) : ComputableInPolyTime (pad cap) C C := by
  have literal : ComputableInPolyTime (fun l : Literal Nat => (source l.1,l.2)) L L :=
    (source_poly.comp (fst N B)).prod (snd N B)
  have main := map (map literal)
  have added := flatMapWithInput (f := fun (_ : CNF Nat) t => gadget t) (tags_poly cap)
    (gadget_poly.comp (snd C T))
  exact (listAppend' main added).of_enc_eq (fun _ => rfl)

abbrev Fixed (cap : Nat) := {f : CNF Nat // HornPair.LinearThree f ∧ AutarkyProfile.prepare f = f ∧
  FourLiteralCollapse.pick f = none ∧ OneTerminalBatch.run cap f = f}

def encFixed (cap : Nat) : Fixed cap ↪ List Bool := (Function.Embedding.subtype _).trans C

def fixedSAT (cap : Nat) : Set (Fixed cap) := {f | f.1.Satisfiable}

theorem three_stages_fixed {cap : Nat} (f : Fixed cap) :
    FourLiteralCollapse.reduce (AutarkyProfile.prepare (OneTerminalBatch.run cap f.1)) = f.1 := by
  simp only [f.2.2.2.2,f.2.2.1,FourLiteralCollapse.reduce,f.2.2.2.1,Option.elim_none]

def toFixed (cap : Nat) (f : CNF Nat) : Fixed cap :=
  ⟨pad cap (LinearEncoding.reduce f),pad_linear cap (LinearEncoding.reduce_linear f).1,
    profile_fixed cap _,paired_fixed (LinearEncoding.reduce_linear f).1,one_boundary_fixed cap _⟩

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

end CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding
