import ResidualScopeFormulaHullTriple
import ResidualScopeClauseHullNative
import ResidualCommonPivotNative
import ResidualTwoTerminalNative
import CslibFrontier.Computability.Complexity.Classes.NP.Closure

/-! A shared pivot exposes only binary cofactors while the three clause choices are streamed. -/
namespace CanonicalResidual.PinSummary.ClauseHull.Formula

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineUnionRecognition (Closed)

private theorem common_eq (f : CNF Nat) (v : Nat) : CommonPivot.common f v = common f v := by
  apply Bool.eq_iff_iff.mpr
  rw [CommonPivot.common_iff,common_iff]
  simp only [mem_names]

theorem find_common {f : CNF Nat} {l : Lit} (found : CommonPivot.find f = some l) :
    common f l.1 = true := by
  rw [← common_eq]
  exact CommonPivot.find_sound found

private theorem find_none {f : CNF Nat} (nonempty : f ≠ []) (miss : CommonPivot.find f = none) :
    ∀ v, common f v = false := by
  obtain ⟨r,rest,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  intro v
  cases flag : common (r :: rest) v
  · rfl
  · have found := CommonPivot.find_exists ((common_eq (r :: rest) v).trans flag)
    rw [miss] at found
    contradiction

private def searchThird (p : Prepared) (r s : Clause Nat) : Bool :=
  p.1.1.any (fun t => tryPrepared p (r,s,t))

private def searchSecond (p : Prepared) (r : Clause Nat) : Bool :=
  p.1.1.any (searchThird p r)

def scan (p : Prepared) : Bool := p.1.1.any (searchSecond p)

theorem scan_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (clean : ∀ r ∈ f, taut r = false) {v : Nat} (shared : common f v = true) :
    scan (prepare f v) = true ↔ ¬ Closed f := by
  rw [not_closed_iff_triple f clean]
  simp only [scan,searchSecond,searchThird,prepare,List.any_eq_true]
  constructor
  · rintro ⟨r,hr,s,hs,t,ht,hit⟩
    exact ⟨r,hr,s,hs,t,ht,(tryTriple_exact width shared hr hs ht).mp hit⟩
  · rintro ⟨r,hr,s,hs,t,ht,hit⟩
    exact ⟨r,hr,s,hs,t,ht,(tryTriple_exact width shared hr hs ht).mpr hit⟩

def runEffective (g : CNF Nat) : Option Bool :=
  (CommonPivot.find g).elim (if g.isEmpty then some true else none)
    (fun l => some (!(scan (prepare g l.1))))

def run (f : CNF Nat) : Option Bool := runEffective (effective f)

theorem run_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {b : Bool} (returned : run f = some b) : b = true ↔ Readable f := by
  let g := effective f
  have gwidth : ∀ r ∈ g, r.length ≤ 3 := fun r used => width r (effective_mem.mp used).1
  have clean : ∀ r ∈ g, taut r = false := fun _ used => (effective_mem.mp used).2
  change runEffective g = some b at returned
  rw [← closed_iff_readable,← effective_closed]
  change b = true ↔ Closed g
  cases search : CommonPivot.find g with
  | none =>
    rw [runEffective,search] at returned
    cases hg : g with
    | nil =>
      have same : b = true := by simpa [hg] using returned
      simp [same,empty_closed]
    | cons r rest =>
      simp [hg] at returned
  | some l =>
    have result : some (!(scan (prepare g l.1))) = some b := by
      simpa only [runEffective,search,Option.elim] using returned
    have same := Option.some.inj result
    rw [← same]
    have eq := scan_exact gwidth clean (find_common search)
    cases check : scan (prepare g l.1)
    · have yes : Closed g := by
        by_contra no
        have hit := eq.mpr no
        rw [check] at hit
        contradiction
      simp [yes]
    · have no := eq.mp check
      simp [no]

theorem run_none_iff_unsat {f : CNF Nat} (returned : run f = none) :
    Readable f ↔ ¬ f.Satisfiable := by
  let g := effective f
  have clean : ∀ r ∈ g, taut r = false := fun _ used => (effective_mem.mp used).2
  change runEffective g = none at returned
  have found : CommonPivot.find g = none := by
    cases e : CommonPivot.find g
    · rfl
    · simp [runEffective,e] at returned
  have nonempty : g ≠ [] := by
    intro eq
    rw [runEffective,found] at returned
    simp [eq] at returned
  have sameSat : g.Satisfiable ↔ f.Satisfiable := exists_congr (fun a => by
    rw [show g.eval a = f.eval a from effective_eval f a])
  rw [← closed_iff_readable,← effective_closed,← sameSat]
  exact no_common_closed_iff_unsat clean nonempty (find_none nonempty found)

def decideKnownSat (f : CNF Nat) : Bool := (run f).getD false

theorem decideKnownSat_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (sat : f.Satisfiable) : decideKnownSat f = true ↔ Readable f := by
  cases checked : run f with
  | none => simp [decideKnownSat,checked,run_none_iff_unsat checked,sat]
  | some b => simpa [decideKnownSat,checked] using run_exact width checked

def language : Set (CNF Nat) := {f | Readable f}

theorem readable_coNP_hard : coNPHard encCNF language := by
  have eq : language = AffineUnionRecognition.language := by
    ext f
    exact (closed_iff_readable f).symm
  rw [eq]
  exact AffineUnionRecognition.closure_coNP_hard

theorem hardness_query_declined (f : CNF Nat) : run (AffineUnionRecognition.query f) = none := by
  let g := effective (AffineUnionRecognition.query f)
  have left : [(0,true)] ∈ g :=
    effective_mem.mpr ⟨by simp [AffineUnionRecognition.query],by decide +kernel⟩
  have right : [(1,true)] ∈ g :=
    effective_mem.mpr ⟨by simp [AffineUnionRecognition.query],by decide +kernel⟩
  have miss : CommonPivot.find g = none := by
    cases found : CommonPivot.find g with
    | none => rfl
    | some l =>
      have shared := common_iff.mp (find_common found)
      have a : l.1 = 0 := by simpa [names] using shared _ left
      have b : l.1 = 1 := by simpa [names] using shared _ right
      exact (Nat.zero_ne_one (a.symm.trans b)).elim
  have nonempty : g ≠ [] := by
    intro eq
    simp [eq] at left
  change runEffective g = none
  simp [runEffective,miss,nonempty]

def unresolved : Set (CNF Nat) := {f | (∀ r ∈ f, r.length ≤ 3) ∧ run f = none ∧ Readable f}

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encPair C N
private abbrev RR := encPair R R
private abbrev T := encPair R RR
private abbrev E := encPair V (encPair C C)
private abbrev A := encPair E R
private abbrev D := encPair A R
private abbrev O := encOption B

theorem effective_poly : ComputableInPolyTime effective C C := by
  unfold effective
  exact filter (bool_not.comp taut_poly)

private theorem badBit_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => badBit p.1 p.2) (encPair R N) B := by
  let pair := (snd R N).prod (const (encOut := B) true)
  exact bool_not.comp (PureSweep.contains_poly.comp ((fst R N).prod pair))

private theorem tripleBit_poly :
    ComputableInPolyTime (fun p : Triple × Nat => tripleBit p.1 p.2) (encPair T N) B := by
  let source := fst T N
  let name := snd T N
  let first := badBit_poly.comp (source.fst'.prod name)
  let second := badBit_poly.comp (source.snd'.fst'.prod name)
  let third := badBit_poly.comp (source.snd'.snd'.prod name)
  exact bool_xor.comp ((bool_xor.comp (first.prod second)).prod third)

private theorem commonPins_poly : ComputableInPolyTime commonPins T R := by
  let arg := fst T L
  let name := (snd T L).fst'
  have second := hasName_poly.comp (arg.snd'.fst'.prod name)
  have third := hasName_poly.comp (arg.snd'.snd'.prod name)
  have hits : ComputableInPolyTime (fun p : Triple × Lit => hasName p.1.2.1 p.2.1 && hasName p.1.2.2 p.2.1)
      (encPair T L) B := bool_and' second third
  have kept := filterWithInput (test := fun (t : Triple) l => hasName t.2.1 l.1 && hasName t.2.2 l.1)
    (fst R RR) hits
  have value := tripleBit_poly.comp (arg.prod name)
  exact mapWithInput (f := fun (t : Triple) l => (l.1,tripleBit t l.1)) kept (name.prod value)

theorem prepare_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => prepare p.1 p.2) V E := by
  have side (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.restrict p.2 b) V C :=
    TwoTerminal.restrict_poly.comp ((fst C N).prod ((snd C N).prod (const b)))
  exact id'.prod ((side false).prod (side true))

private theorem tryPrepared_poly :
    ComputableInPolyTime (fun p : Prepared × Triple => tryPrepared p.1 p.2) (encPair E T) B := by
  let state := fst E T
  let t := snd E T
  let bit := tripleBit_poly.comp (t.prod state.fst'.snd')
  let root := bit.ite state.snd'.snd' state.snd'.fst'
  have unit : ComputableInPolyTime (fun l : Lit => [l]) L R := cons' id' (const [])
  have pins := (map unit).comp (commonPins_poly.comp t)
  exact TwoSAT.computableInPolyTime_solve.comp (listAppend' root pins)

private theorem searchThird_poly :
    ComputableInPolyTime (fun p : (Prepared × Clause Nat) × Clause Nat => searchThird p.1.1 p.1.2 p.2)
      D B := by
  let p := fst D R
  let t := snd D R
  have packed : ComputableInPolyTime
      (fun p : ((Prepared × Clause Nat) × Clause Nat) × Clause Nat =>
        (p.1.1.1,(p.1.1.2,p.1.2,p.2))) (encPair D R) (encPair E T) :=
    p.fst'.fst'.prod (p.fst'.snd'.prod (p.snd'.prod t))
  have body := tryPrepared_poly.comp packed
  exact anyWithInput (test := fun (p : (Prepared × Clause Nat) × Clause Nat) t =>
    tryPrepared p.1.1 (p.1.2,p.2,t)) (fst A R).fst'.fst'.fst' body

private theorem searchSecond_poly :
    ComputableInPolyTime (fun p : Prepared × Clause Nat => searchSecond p.1 p.2) A B :=
  anyWithInput (test := fun (p : Prepared × Clause Nat) s => searchThird p.1 p.2 s)
    (fst E R).fst'.fst' searchThird_poly

private theorem scan_poly : ComputableInPolyTime scan E B :=
  anyWithInput (test := searchSecond) (fst V (encPair C C)).fst' searchSecond_poly

private theorem runEffective_poly : ComputableInPolyTime runEffective C O := by
  have empty : ComputableInPolyTime (fun f : CNF Nat => f.isEmpty) C B := by fun_prop
  have fallback := empty.ite (const (some true)) (const (encOut := O) none)
  have pick : ComputableInPolyTime (fun p : CNF Nat × Lit => (p.1,p.2.1)) (encPair C L) V :=
    (fst C L).prod (snd C L).fst'
  have scanned := scan_poly.comp (prepare_poly.comp pick)
  exact optionElimWithInput (body := fun (f : CNF Nat) (l : Lit) => some (!(scan (prepare f l.1))))
    CommonPivot.find_poly fallback ((optionSome B).comp (bool_not.comp scanned))

theorem run_poly : ComputableInPolyTime run C O := runEffective_poly.comp effective_poly

theorem decideKnownSat_poly : ComputableInPolyTime decideKnownSat C B := by
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => b) run_poly (const false)
    (snd C B)).of_enc_eq (fun f => by cases h : run f <;> simp [decideKnownSat,h])

theorem unresolved_coNP_hard : coNPHard encCNF unresolved := by
  have reduce : PolyTimeReducible encCNF encCNF UNSAT unresolved :=
    ⟨AffineUnionRecognition.query,AffineUnionRecognition.query_polynomial,fun f => by
      have width := AffineUnionRecognition.query_width f
      have decline := hardness_query_declined f
      change f ∈ UNSAT ↔ (∀ r ∈ AffineUnionRecognition.query f, r.length ≤ 3) ∧
        run (AffineUnionRecognition.query f) = none ∧ Readable (AffineUnionRecognition.query f)
      have outcome := (AffineUnionRecognition.query_closed_iff_unsat f).symm.trans
        (closed_iff_readable (AffineUnionRecognition.query f))
      exact ⟨fun h => ⟨width,decline,outcome.mp (mem_UNSAT.mp h)⟩,
        fun h => mem_UNSAT.mpr (outcome.mpr h.2.2)⟩⟩
  exact CookLevin.UNSAT_coNPComplete.2.trans reduce

private theorem widthTest_iff (f : CNF Nat) : BinaryLookahead.widthTest f = true ↔
    ∀ r ∈ f, r.length ≤ 3 := by
  simp [BinaryLookahead.widthTest,List.all_eq_true]

private theorem widthTest_poly : ComputableInPolyTime BinaryLookahead.widthTest C B := by
  unfold BinaryLookahead.widthTest
  fun_prop

private def unresolvedGuard (f : CNF Nat) : Bool := BinaryLookahead.widthTest f && !(run f).isSome

private theorem unresolvedGuard_poly : ComputableInPolyTime unresolvedGuard C B :=
  bool_and' widthTest_poly (bool_not.comp (optionIsSome run_poly))

theorem unresolved_coNP_complete : coNPComplete encCNF unresolved := by
  have eq : unresolved = {f | unresolvedGuard f = true} ∩ UNSAT := by
    ext f
    change ((∀ r ∈ f, r.length ≤ 3) ∧ run f = none ∧ Readable f) ↔
      unresolvedGuard f = true ∧ f ∈ UNSAT
    have option : (!(run f).isSome) = true ↔ run f = none := by cases run f <;> simp
    simp only [unresolvedGuard,Bool.and_eq_true,widthTest_iff,option,mem_UNSAT,and_assoc]
    exact and_congr_right (fun _ => and_congr_right (fun h => run_none_iff_unsat h))
  have guard : {f | unresolvedGuard f = true} ∈ P C :=
    mem_P.mpr ⟨unresolvedGuard,unresolvedGuard_poly,fun _ => Iff.rfl⟩
  refine ⟨?_,unresolved_coNP_hard⟩
  rw [eq]
  exact inter_mem_coNP (P_subset_coNP guard) CookLevin.UNSAT_coNPComplete.1

def widthLanguage : Set (CNF Nat) := {f | (∀ r ∈ f, r.length ≤ 3) ∧ Readable f}

private def positive (f : CNF Nat) : Bool := BinaryLookahead.widthTest f && decideKnownSat f

private theorem positive_poly : ComputableInPolyTime positive C B :=
  bool_and' widthTest_poly decideKnownSat_poly

theorem widthLanguage_coNP_complete : coNPComplete encCNF widthLanguage := by
  have eq : widthLanguage = {f | positive f = true} ∪ unresolved := by
    ext f
    change ((∀ r ∈ f, r.length ≤ 3) ∧ Readable f) ↔ positive f = true ∨
      ((∀ r ∈ f, r.length ≤ 3) ∧ run f = none ∧ Readable f)
    simp only [positive,Bool.and_eq_true,widthTest_iff,← and_or_left]
    apply and_congr_right
    intro width
    cases out : run f with
    | none => simp [decideKnownSat,out]
    | some b => simp [decideKnownSat,out,run_exact width out]
  have pos : {f | positive f = true} ∈ P C := mem_P.mpr ⟨positive,positive_poly,fun _ => Iff.rfl⟩
  have lower : PolyTimeReducible encCNF encCNF UNSAT widthLanguage :=
    ⟨AffineUnionRecognition.query,AffineUnionRecognition.query_polynomial,fun f => by
      have yes : (∀ r ∈ AffineUnionRecognition.query f, r.length ≤ 3) := AffineUnionRecognition.query_width f
      change f ∈ UNSAT ↔ (∀ r ∈ AffineUnionRecognition.query f, r.length ≤ 3) ∧
        Readable (AffineUnionRecognition.query f)
      rw [and_iff_right yes,mem_UNSAT,← closed_iff_readable]
      exact (AffineUnionRecognition.query_closed_iff_unsat f).symm⟩
  refine ⟨?_,CookLevin.UNSAT_coNPComplete.2.trans lower⟩
  rw [eq]
  exact union_mem_coNP (P_subset_coNP pos) unresolved_coNP_complete.1
end CanonicalResidual.PinSummary.ClauseHull.Formula
