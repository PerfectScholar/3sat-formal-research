import ResidualDenseLinearPadding
import ResidualCNFPinHallNative
import ResidualScopeGuardStarTriangleFreeNative

namespace CanonicalResidual.DenseLinearPadding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.SharedXORFactors.BinaryFeedback

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat

private theorem home_poly : ComputableInPolyTime home N N :=
  binary_mul' (const 16) id'

private theorem gadget_row_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (localName p.1)) (encPair N R) R := by
  let root := (fst (encPair N R) L).fst'
  let lit := snd (encPair N R) L
  have coded : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => localName p.1.1 p.2.1)
      (encPair (encPair N R) L) N := binary_add' (home_poly.comp root) lit.fst'
  exact mapWithInput (f := fun (p : Nat × Clause Nat) (l : Literal Nat) => (localName p.1 l.1,l.2))
    (snd N R) (coded.prod lit.snd')

private theorem relabel_block_poly (rows : CNF Nat) :
    ComputableInPolyTime (fun v : Nat => rows.relabel (localName v)) N C :=
  mapWithInput (f := fun (v : Nat) (r : Clause Nat) => r.relabel (localName v))
    (const (encIn := N) (encOut := C) rows) gadget_row_poly

private theorem gadget_poly : ComputableInPolyTime gadget N C :=
  relabel_block_poly table

theorem pad_poly : ComputableInPolyTime pad C C := by
  have newLit : ComputableInPolyTime (fun l : Literal Nat => (home l.1,l.2)) L L :=
    (home_poly.comp (fst N encBool)).prod (snd N encBool)
  have main := map (map newLit)
  have blocks := flatMapWithInput (f := fun (_ : CNF Nat) v => gadget v)
    (CNF.computableInPolyTime_distinctVars N) (gadget_poly.comp (snd C N))
  exact listAppend' main blocks

abbrev Fixed := {f : CNF Nat // HornPair.LinearThree f ∧ CNFPinHall.Dense f ∧ PureSweep.BothSigns f}

def encFixed : Fixed ↪ List Bool := (Function.Embedding.subtype _).trans C
def fixedSAT : Set Fixed := {p | p.1.Satisfiable}

theorem fixed_operations (p : Fixed) :
    (∀ scope, CNFPinHall.trim (p.1,scope) = p.1) ∧ PureSweep.prepare p.1 = p.1 ∧
      Pairs.learned (Pairs.factorize p.1) = seed (Pairs.factorize p.1) := by
  exact ⟨fun scope => CNFPinHall.trim_eq_of_dense (p.1,scope)
    (fun r hr => (p.2.1.1 r hr).1.le) p.2.2.1,
    PureSweep.prepare_of_both p.2.2.2,Pairs.linear_fixed p.2.1⟩

theorem hall_run_eq_pair (p : Fixed) (nonempty : p.1 ≠ []) :
    CNFPinHall.run p.1 = Pairs.run p.1 := by
  have pinned : CNFPinHall.pinned (p.1,[]) = p.1 := by
    simpa [CNFPinHall.pinned,CNFPinHall.pinRows] using (fixed_operations p).1 []
  have populated : p.1.isEmpty = false := by
    cases rows : p.1 with
    | nil => exact (nonempty rows).elim
    | cons => rfl
  cases reply : Pairs.run p.1 <;>
    simp [CNFPinHall.run,CNFPinHall.runPinned,CNFPinHall.decideSmall,pinned,populated,CNFPinHall.pinRows,reply]

namespace Source

open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

def toFixed (g : Padding.Gadget) (f : CNF Nat) : Fixed :=
  ⟨pad (Encoding.reduce g f),pad_linear (Encoding.reduce_shape g f).1.1,pad_dense _,pad_both_signs _⟩

theorem toFixed_poly (g : Padding.Gadget) : ComputableInPolyTime (toFixed g) C encFixed :=
  (pad_poly.comp (Encoding.reduce_poly g)).of_enc_eq (fun _ => rfl)

theorem reduction (g : Padding.Gadget) : PolyTimeReducible C encFixed EUThreeSAT fixedSAT :=
  ⟨toFixed g,toFixed_poly g,fun f => ((pad_sat _).trans (Encoding.reduce_exact g f)).symm⟩

end Source

theorem fixed_hard : NPHard encFixed fixedSAT := by
  obtain ⟨g⟩ :=
    PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding.gadget_exists
  exact EUThreeSAT_npHard.trans (Source.reduction g)

theorem fixed_complete : NPComplete encFixed fixedSAT := by
  have project : ComputableInPolyTime (fun p : Fixed => p.1) encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed C fixedSAT ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r hr => (p.2.1.1 r hr).1.le)).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,fixed_hard⟩

theorem P_eq_NP_of_fixed_solver (ask : Fixed → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ p, ask p = true ↔ p.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  fixed_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.DenseLinearPadding
