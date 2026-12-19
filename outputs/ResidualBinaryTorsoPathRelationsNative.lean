import ResidualBinaryTorsoPathRelations
import ResidualPhaseRelayChainNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

namespace CanonicalResidual.BinaryTorsoPath

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encNames := encList encNat
abbrev encTriple := encPair encNat (encPair encNat encNat)
abbrev encCell := encPair encTriple encCNF
abbrev encCells := encList encCell
abbrev encPlan := encPair encNat (encPair encNat encCells)
abbrev encTable := encPair (encPair encBool encBool) (encPair encBool encBool)
abbrev encInput := encPair encCNF encPlan

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

def check (p : Plan) : Bool :=
  (decide (names p.1 p.2.2).Nodup &&
    decide (p.2.2.map left ++ [p.2.1] = p.1 :: p.2.2.map right)) && p.2.2.all fits

def inside (f g : CNF Nat) : Bool := f.all g.contains

def solve (p : CNF Nat × Plan) : Option Bool :=
  let assembled := formula p.2.2.2
  if check p.2 && inside p.1 assembled && inside assembled p.1
  then some (nonempty (summary p.2.2.2))
  else none

theorem check_exact (p : Plan) :
    check p = true ↔ Valid p.1 p.2.1 p.2.2 := by
  simp [check,Valid,aligned,Bool.and_eq_true,List.all_eq_true,and_assoc]

theorem inside_exact (f g : CNF Nat) : inside f g = true ↔ f ⊆ g := by
  change inside f g = true ↔ ∀ r ∈ f, r ∈ g
  simp [inside,List.all_eq_true]

theorem solve_certified {f : CNF Nat} {p : Plan} (ok : Valid p.1 p.2.1 p.2.2)
    (same : ∀ r, r ∈ f ↔ r ∈ formula p.2.2) :
    ∃ b, solve (f,p) = some b ∧ (b = true ↔ f.Satisfiable) := by
  have go := (check_exact p).mpr ok
  have gg := (inside_exact f (formula p.2.2)).mpr (fun r h => (same r).mp h)
  have gf := (inside_exact (formula p.2.2) f).mpr (fun r h => (same r).mpr h)
  refine ⟨nonempty (summary p.2.2),by simp [solve,go,gg,gf],(summary_decides ok).trans ?_⟩
  constructor <;> rintro ⟨a,ma⟩ <;> refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩ <;> intro r hr
  · exact (CNF.eval_eq_true_iff ..).mp ma r ((same r).mp hr)
  · exact (CNF.eval_eq_true_iff ..).mp ma r ((same r).mpr hr)

theorem solve_exact {f : CNF Nat} {p : Plan} {b : Bool} (answer : solve (f,p) = some b) :
    b = true ↔ f.Satisfiable := by
  have result := answer
  change (if check p && inside f (formula p.2.2) && inside (formula p.2.2) f
    then some (nonempty (summary p.2.2)) else none) = some b at answer
  split at answer
  next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨_,computed,correct⟩ := solve_certified ((check_exact p).mp h.1.1)
      (fun r => ⟨fun hr => (inside_exact ..).mp h.1.2 hr,fun hr => (inside_exact ..).mp h.2 hr⟩)
    rw [computed] at result
    exact (Option.some.inj result) ▸ correct
  next => contradiction

set_option maxHeartbeats 900000

private theorem fits_poly : ComputableInPolyTime fits encCell encBool := by
  have rowTest : ComputableInPolyTime (fun p : Cell × Clause Nat =>
      p.2.all fun l => (l.1 == left p.1) || (l.1 == mid p.1) || (l.1 == right p.1))
      (encPair encCell R) encBool := by
    let base := fst (encPair encCell R) L
    let ns := base.fst'.fst'
    let name := (snd (encPair encCell R) L).fst'
    exact allWithInput (snd encCell R)
      (bool_or' (bool_or' (beq name ns.fst') (beq name ns.snd'.fst')) (beq name ns.snd'.snd'))
  exact allWithInput (snd encTriple encCNF) rowTest

private theorem eval_poly (x m y : Bool) :
    ComputableInPolyTime (fun g : Cell => (rows g).eval (assign g x m y)) encCell encBool := by
  have rowTest : ComputableInPolyTime (fun p : Cell × Clause Nat =>
      p.2.eval (assign p.1 x m y)) (encPair encCell R) encBool := by
    let base := fst (encPair encCell R) L
    let ns := base.fst'.fst'
    let lit := snd (encPair encCell R) L
    let name := lit.fst'
    let read := (beq name ns.fst').ite (const x (encOut := encBool))
      ((beq name ns.snd'.snd').ite (const y (encOut := encBool)) (const m (encOut := encBool)))
    exact anyWithInput (test := fun (p : Cell × Clause Nat) l => Literal.eval (assign p.1 x m y) l)
      (snd encCell R) (beq read lit.snd')
  exact allWithInput (snd encTriple encCNF) rowTest

theorem localTable_poly : ComputableInPolyTime localTable encCell encTable := by
  let entry (x y : Bool) := bool_or' (eval_poly x false y) (eval_poly x true y)
  exact ((entry false false).prod (entry false true)).prod
    ((entry true false).prod (entry true true))

private theorem get_poly {A : Type} {encA : A ↪ List Bool} {f : A → Table}
    (h : ComputableInPolyTime f encA encTable) (x y : Bool) :
    ComputableInPolyTime (fun a => get (f a) x y) encA encBool := by
  cases x <;> cases y
  · exact h.fst'.fst'
  · exact h.fst'.snd'
  · exact h.snd'.fst'
  · exact h.snd'.snd'

private theorem combine_poly :
    ComputableInPolyTime (fun p : Table × Cell => join (localTable p.2) p.1)
      (encPair encTable encCell) encTable := by
  let a := localTable_poly.comp (snd encTable encCell)
  let b := fst encTable encCell
  let entry (x z : Bool) := bool_or'
    (bool_and' (get_poly a x false) (get_poly b false z))
    (bool_and' (get_poly a x true) (get_poly b true z))
  exact ((entry false false).prod (entry false true)).prod
    ((entry true false).prod (entry true true))

private theorem table_length (t : Table) : (encTable t).length = 13 := by
  rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem summary_poly : ComputableInPolyTime summary encCells encTable := by
  have run := foldl_of_bounded_growth (list := List.reverse (α := Cell))
    (init := fun (_ : List Cell) => identity) (step := fun t g => join (localTable g) t)
    (listReverse encCell) (const identity) combine_poly
    (growth := 0) (fun state value => by rw [table_length,table_length,Nat.add_zero])
  exact run.of_enc_eq (fun gs => by simp only [summary,List.foldr_eq_foldl_reverse])

theorem formula_poly : ComputableInPolyTime formula encCells encCNF := by
  exact flatMapWithInput (id' (encIn := encCells)) ((snd encTriple encCNF).comp (snd encCells encCell))

private theorem names_poly :
    ComputableInPolyTime (fun p : Plan => names p.1 p.2.2) encPlan encNames := by
  let source := snd encNat (encPair encNat encCells)
  let cell := (snd encPlan encCell).fst'.snd'
  have newNames := cons' cell.fst' (cons' cell.snd' (const [] (encOut := encNames)))
  exact cons' (fst encNat (encPair encNat encCells)) (flatMapWithInput source.snd' newNames)

theorem check_poly : ComputableInPolyTime check encPlan encBool := by
  let first := fst encNat (encPair encNat encCells)
  let rest := snd encNat (encPair encNat encCells)
  let cells := rest.snd'
  have lefts := mapWithInput (f := fun (_ : Plan) g => left g)
    cells ((fst encTriple encCNF).fst'.comp (snd encPlan encCell))
  have rights := mapWithInput (f := fun (_ : Plan) g => right g)
    cells ((fst encTriple encCNF).snd'.snd'.comp (snd encPlan encCell))
  have front := listAppend' lefts (cons' rest.fst' (const [] (encOut := encNames)))
  have back := cons' first rights
  have fit := allWithInput (test := fun (_ : Plan) g => fits g)
    cells (fits_poly.comp (snd encPlan encCell))
  exact bool_and' (bool_and' (decide_nodup names_poly) (front.decide_eq' back)) fit

theorem inside_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => inside p.1 p.2)
      (encPair encCNF encCNF) encBool := by
  let base := fst (encPair encCNF encCNF) R
  exact allWithInput (fst encCNF encCNF) (contains base.snd' (snd (encPair encCNF encCNF) R))

private theorem nonempty_poly : ComputableInPolyTime nonempty encTable encBool := by
  let front := fst (encPair encBool encBool) (encPair encBool encBool)
  let rear := snd (encPair encBool encBool) (encPair encBool encBool)
  exact bool_or' (bool_or' (bool_or' front.fst' front.snd') rear.fst') rear.snd'

theorem solve_poly : ComputableInPolyTime solve encInput (encOption encBool) := by
  let f := fst encCNF encPlan
  let p := snd encCNF encPlan
  have expanded := formula_poly.comp p.snd'.snd'
  have g1 := inside_poly.comp (f.prod expanded)
  have g2 := inside_poly.comp (expanded.prod f)
  have go := bool_and' (bool_and' (check_poly.comp p) g1) g2
  have answer := (optionSome encBool).comp (nonempty_poly.comp (summary_poly.comp p.snd'.snd'))
  exact go.ite answer (const none)

end CanonicalResidual.BinaryTorsoPath
