import ResidualChainResourceLiveDemandSplitFixed
import ResidualChainResourceHardnessNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 730000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair R U
private abbrev S := encPair U N
private abbrev Ns := encList N
private abbrev Ds := encList Ns

private theorem hub_poly : ComputableInPolyTime hub N N := binary_mul' (const 2) id'

private theorem copy_poly : ComputableInPolyTime (fun p : Nat × Nat => copy p.1 p.2) S N :=
  binary_add' (binary_mul' (const 2) (binary_pair' (unary_to_binary.comp (fst U N)) (snd U N))) (const 1)

private theorem bodies_poly : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.map body) C C := by
  let source := fst I L
  let lit := snd I L
  let fresh := copy_poly.comp (source.snd'.prod lit.fst')
  have row : ComputableInPolyTime body I R :=
    mapWithInput (f := fun (p : Clause Nat × Nat) l => copyLit p.2 l) (fst R U) (fresh.prod lit.snd')
  exact (map row).comp (zipIdx R)

private theorem sites_poly : ComputableInPolyTime sites C (encList S) := by
  let fromRow := (fst I L).snd'
  let name := (snd I L).fst'
  have row := mapWithInput (f := fun (p : Clause Nat × Nat) (l : Literal Nat) => (p.2,l.1))
    (fst R U) (fromRow.prod name)
  exact (flatten S).comp ((map row).comp (zipIdx R))

private theorem wire_poly (b : Bool) : ComputableInPolyTime (wire b) S R := by
  let h := hub_poly.comp (snd U N)
  let c := copy_poly
  cases b
  · exact cons' (c.prod (const false)) (cons' (h.prod (const true)) (const []))
  · exact cons' (h.prod (const false)) (cons' (c.prod (const true)) (const []))

theorem split_poly : ComputableInPolyTime split C C := by
  let forward := (map (wire_poly true)).comp sites_poly
  let reverse := (map (wire_poly false)).comp sites_poly
  exact listAppend' (listAppend' bodies_poly forward) reverse

theorem encode_poly : ComputableInPolyTime encode C C := Hardness.encode_poly.comp split_poly

def menuWidth (f : CNF Nat) : Bool := (demands f).all fun r => r.length == 3 || r.length == 2

theorem menuWidth_exact (f : CNF Nat) : menuWidth f = true ↔ ∀ r ∈ demands f,r.length = 3 ∨ r.length = 2 := by
  simp [menuWidth,List.all_eq_true,Bool.or_eq_true]

private theorem menuWidth_poly : ComputableInPolyTime menuWidth C B := by
  let len := (length_list N).comp (snd Ds Ns)
  let short := bool_or' (beq len (const 3)) (beq len (const 2))
  exact (allWithInput (test := fun (_ : Demands) (r : List Nat) => r.length == 3 || r.length == 2) id' short).comp demands_poly

def shapeCheck (f : CNF Nat) : Bool := checked f && (Hardness.widthCheck f &&
    (menuWidth f && (LiveDemand.trimmed f == demands f)))

theorem shapeCheck_exact (f : CNF Nat) : shapeCheck f = true ↔ checked f = true ∧
    (∀ r ∈ f,r.length ≤ 3) ∧ (∀ r ∈ demands f,r.length = 3 ∨ r.length = 2) ∧
    LiveDemand.trimmed f = demands f := by
  simp only [shapeCheck,Bool.and_eq_true,Hardness.widthCheck_iff,menuWidth_exact,beq_iff_eq]

theorem shapeCheck_poly : ComputableInPolyTime shapeCheck C B :=
  bool_and' checked_poly (bool_and' Hardness.widthCheck_poly
    (bool_and' menuWidth_poly (beq LiveDemand.trimmed_poly demands_poly)))

theorem encode_shape (f : CNF Nat) (well : f.IsExactThreeDistinct) : shapeCheck (encode f) = true :=
  (shapeCheck_exact _).mpr ⟨Hardness.checked_encode _,Hardness.width_encode _,
    fun _ hr => encode_menus f well hr,encode_fixed f well⟩

def FixedSAT : Set (CNF Nat) := {f | shapeCheck f = true ∧ f.Satisfiable}

def reduce (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then encode f else [[]]

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite encode_poly (const [[]])

private theorem emptyClause_no : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by simp [CNF.Satisfiable,CNF.eval_cons]

theorem reduction : PolyTimeReducible C C EUThreeSAT FixedSAT := by
  refine ⟨reduce,reduce_poly,?_⟩
  intro f
  by_cases guard : EUThreeSAT.syntaxCheck f = true
  · have well := (EUThreeSAT.syntaxCheck_iff f).mp guard
    rw [reduce,ite_eq_left guard]
    exact ⟨fun h => ⟨encode_shape f well,(encode_sat f).mpr h.2⟩,
      fun h => ⟨well,(encode_sat f).mp h.2⟩⟩
  · rw [reduce,ite_eq_right guard]
    exact ⟨fun h => (guard ((EUThreeSAT.syntaxCheck_iff f).mpr h.1)).elim,fun h => (emptyClause_no h.2).elim⟩

theorem fixed_complete : NPComplete C FixedSAT := by
  have back : PolyTimeReducible C C FixedSAT ThreeSAT := by
    refine ⟨fun f => if shapeCheck f then f else [[]],shapeCheck_poly.ite id' (const [[]]),?_⟩
    intro f
    change f ∈ FixedSAT ↔ (if shapeCheck f then f else [[]]) ∈ ThreeSAT
    by_cases ready : shapeCheck f = true
    · rw [ite_eq_left ready]
      exact ⟨fun h => ⟨((shapeCheck_exact f).mp ready).2.1,h.2⟩,fun h => ⟨ready,h.2⟩⟩
    · rw [ite_eq_right ready]
      exact ⟨fun h => (ready h.1).elim,fun h => (emptyClause_no h.2).elim⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,EUThreeSAT_npHard.trans reduction⟩

theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (exactOn : ∀ f, shapeCheck f = true → (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have mem : FixedSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => shapeCheck f && ask f,bool_and' shapeCheck_poly native,?_⟩
    intro f
    rw [Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1,(exactOn f h.1).mpr h.2⟩,fun h => ⟨h.1,(exactOn f h.1).mp h.2⟩⟩
  exact fixed_complete.P_eq_NP_of_mem_P mem enc

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split
