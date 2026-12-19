import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFixedPadding

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Realization.Recovery.Unordered (matchesRow matchesRow_poly)

set_option maxHeartbeats 1550000
set_option maxRecDepth 5300

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Request := encPair C R

theorem firstSupport_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => firstSupport p.1 p.2) Request (encOption R) := by
  let candidate := snd Request R
  let query := (fst Request R).snd'
  exact findWithInput (test := fun (p : CNF Nat × Clause Nat) d => matchesRow (p.2,d))
    (fst C R) (matchesRow_poly.comp (query.prod candidate))

theorem supportRep_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => supportRep p.1 p.2) Request R := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat × Clause Nat) (d : Clause Nat) => d)
    firstSupport_poly (snd C R) (snd Request R)
  exact run.of_enc_eq (fun p => by cases h : firstSupport p.1 p.2 <;> simp [supportRep,h])

theorem cleanSupports_poly : ComputableInPolyTime cleanSupports C C :=
  (AutarkyProfile.dedup_poly R).comp (mapWithInput (f := supportRep) id' supportRep_poly)

private theorem original_poly : ComputableInPolyTime original N N :=
  binary_mul' (const 3) id'

private theorem block_poly : ComputableInPolyTime block N C := by
  let onLit := snd N L
  let plus := binary_add' (original_poly.comp (fst N L)) onLit.fst'
  let emit := plus.prod onLit.snd'
  let inRow := fst (encPair N R) L
  let each := mapWithInput (f := fun (p : Nat × Clause Nat) (l : Literal Nat) =>
      (original p.1+l.1,l.2)) (snd N R) (emit.comp (inRow.fst'.prod (snd (encPair N R) L)))
  exact mapWithInput (f := fun (x : Nat) (c : Clause Nat) => c.relabel (fun v => original x+v))
    (const (encOut := C) blockTemplate) each

theorem pad_poly : ComputableInPolyTime pad C C := by
  let source := CNF.computableInPolyTime_relabel original_poly
  let shell := flatMapWithInput (f := fun (_ : CNF Nat) v => block v)
    (CNF.computableInPolyTime_distinctVars N) (block_poly.comp (snd C N))
  exact (listAppend' source shell).comp cleanSupports_poly

def widthOK (f : CNF Nat) : Bool := f.all (fun c => decide (c.length ≤ 3))

theorem widthOK_exact (f : CNF Nat) : widthOK f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by
  simp [widthOK,List.all_eq_true]

theorem widthOK_poly : ComputableInPolyTime widthOK C B :=
  allWithInput (test := fun (_ : CNF Nat) (c : Clause Nat) => decide (c.length ≤ 3)) (id' (encIn := C))
    (unary_le' ((length_list L).comp (snd C R)) (const (encOut := U) 3))

private def reject : CNF Nat := [[]]

private theorem reject_unsat : ¬ reject.Satisfiable := by
  rintro ⟨a,bad⟩
  simp [reject,CNF.eval_cons,Clause.eval_nil] at bad

def FixedLanguage : Set (CNF Nat) :=
  {f | f ∈ ThreeSAT ∧ cleanSupports f = f ∧ reduceCNFFocused f = f}

def encode (f : CNF Nat) : CNF Nat := if widthOK f then pad f else reject

theorem encode_exact (f : CNF Nat) : encode f ∈ FixedLanguage ↔ f ∈ ThreeSAT := by
  cases checked : widthOK f
  · constructor
    · intro hit
      exact (reject_unsat ((by simpa [encode,checked] using hit.1.2) :
        reject.Satisfiable)).elim
    · intro hit
      have fits := (widthOK_exact f).mpr hit.1
      rw [checked] at fits
      contradiction
  · have narrow := (widthOK_exact f).mp checked
    rw [show encode f = pad f by simp [encode,checked]]
    constructor
    · intro hit
      exact ⟨narrow,(pad_exact f).mp hit.1.2⟩
    · intro hit
      exact ⟨⟨pad_width narrow,(pad_exact f).mpr hit.2⟩,cleanSupports_fixed (pad_unique f),pad_fixed f⟩

theorem encode_poly : ComputableInPolyTime encode C C :=
  widthOK_poly.ite pad_poly (const reject)

def fixedFlags (f : CNF Nat) : Bool := (cleanSupports f == f) && (reduceCNFFocused f == f)

theorem fixedFlags_poly : ComputableInPolyTime fixedFlags C B :=
  bool_and' (beq cleanSupports_poly id') (beq reduceCNFFocused_poly id')

def recognizeToThree (f : CNF Nat) : CNF Nat := if fixedFlags f then f else reject

theorem recognizeToThree_exact (f : CNF Nat) : recognizeToThree f ∈ ThreeSAT ↔ f ∈ FixedLanguage := by
  cases tested : fixedFlags f
  · constructor
    · intro hit
      exact (reject_unsat ((by simpa [recognizeToThree,tested] using hit.2) : reject.Satisfiable)).elim
    · intro hit
      have pass : fixedFlags f = true := by simp [fixedFlags,hit.2.1,hit.2.2]
      rw [tested] at pass
      contradiction
  · obtain ⟨distinct,fixed⟩ := (show cleanSupports f = f ∧ reduceCNFFocused f = f by
      simpa [fixedFlags] using tested)
    simp [recognizeToThree,tested,FixedLanguage,distinct,fixed]

theorem fixed_language_hard : NPHard C FixedLanguage := by
  have red : PolyTimeReducible C C ThreeSAT FixedLanguage := ⟨encode,encode_poly,fun f => (encode_exact f).symm⟩
  exact ThreeSAT_npComplete.2.trans red

theorem fixed_language_complete : NPComplete C FixedLanguage := by
  have red : PolyTimeReducible C C FixedLanguage ThreeSAT :=
    ⟨recognizeToThree,fixedFlags_poly.ite id' (const reject),fun f => (recognizeToThree_exact f).symm⟩
  exact ⟨red.mem_NP ThreeSAT_npComplete.1,fixed_language_hard⟩

theorem P_eq_NP_of_fixed_solver (solve : CNF Nat → Bool) (time : ComputableInPolyTime solve C B)
    (correct : ∀ f,(∀ c ∈ f,c.length ≤ 3) → UniqueSupports f → reduceCNFFocused f = f →
      (solve f = true ↔ f.Satisfiable)) {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨(fun f => if widthOK f then solve (pad f) else false),
    widthOK_poly.ite (time.comp pad_poly) (const false),?_⟩
  intro f
  cases h : widthOK f
  · have noWidth : ¬ (∀ c ∈ f,c.length ≤ 3) := fun w => by
      have yes := (widthOK_exact f).mpr w
      rw [h] at yes
      contradiction
    change ((∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable) ↔ _
    simp [h,noWidth]
  · have width := (widthOK_exact f).mp h
    change ((∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable) ↔ _
    have equiv := (correct (pad f) (pad_width width) (pad_unique f) (pad_fixed f)).trans (pad_exact f)
    constructor
    · intro yes
      simpa only [h,ite_true] using equiv.mpr yes.2
    · intro yes
      exact ⟨width,equiv.mp (by simpa only [h,ite_true] using yes)⟩

theorem unit_padding_control :
    reduceCNFFocused [[(0,true)]] = [] ∧
      (pad [[(0,true)]]).length = 5 ∧
      cleanSupports (pad [[(0,true)]]) = pad [[(0,true)]] ∧
      reduceCNFFocused (pad [[(0,true)]]) = pad [[(0,true)]] := by decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed
