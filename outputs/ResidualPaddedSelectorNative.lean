import ResidualPaddedSelectorSpan
import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion (Query encQuery)
open Cofactor (Assignment)

set_option maxHeartbeats 750000

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encIndexed := encPair encRow encUnary
private abbrev encMeta := encPair encUnary encIndexed
private abbrev encStep := encPair encMeta encUnary

private theorem key_poly : ComputableInPolyTime (fun p : (Nat × (Clause Nat × Nat)) × Nat => key p.1.1 p.1.2.2 p.2)
    encStep encNat := by
  let block := fst encMeta encUnary
  let width := unary_to_binary.comp block.fst'
  let index := unary_to_binary.comp block.snd'.snd'
  let slot := unary_to_binary.comp (snd encMeta encUnary)
  exact binary_add' (binary_mul' (binary_add' width (const 1)) index) slot

private theorem prefixVar_poly : ComputableInPolyTime
    (fun p : (Nat × (Clause Nat × Nat)) × Nat => prefixVar p.1.1 p.1.2.2 p.2) encStep encNat :=
  binary_add' (binary_mul' (const 3) key_poly) (const 2)

private theorem selectVar_poly : ComputableInPolyTime
    (fun p : (Nat × (Clause Nat × Nat)) × Nat => selectVar p.1.1 p.1.2.2 p.2) encStep encNat :=
  binary_add' (binary_mul' (const 3) key_poly) (const 1)

private theorem advance_poly : ComputableInPolyTime
    (fun p : (Nat × (Clause Nat × Nat)) × Nat => advanceRow p.1.1 p.1.2.2 p.2) encStep encEqn := by
  let arg := fst encMeta encUnary
  let slot := snd encMeta encUnary
  have successor := prefixVar_poly.comp (arg.prod (unary_add' slot (const 1)))
  have names := cons' prefixVar_poly (cons' selectVar_poly (cons' successor (const ([] : List Nat))))
  exact encAffineEquation_mk_polyTime encNat names (const false)

private theorem picked_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => pickLiteral p.1 p.2) encIndexed encLit := by
  let c := fst encRow encUnary
  let k := snd encRow encUnary
  let test := unary_lt' k ((length_list encLit).comp c)
  let fallback : Literal Nat := (0,true)
  let head := (headD (encA := encLit) (encL := encRow) fallback).comp c
  let entry := listGetDWithInput c k fallback
  refine (test.ite entry head).of_enc_eq fun p => ?_
  by_cases h : p.2 < p.1.length
  · simp [pickLiteral,h]
  · simp [pickLiteral,h,fallback]

private theorem link_poly : ComputableInPolyTime
    (fun p : (Nat × (Clause Nat × Nat)) × Nat => link p.1.1 p.1.2 p.2) encStep encRow := by
  let block := fst encMeta encUnary
  let slot := snd encMeta encUnary
  let lit := picked_poly.comp (block.snd'.fst'.prod slot)
  have raised := (binary_mul' (const 3) lit.fst').prod lit.snd'
  exact cons' (selectVar_poly.prod (const false)) (cons' raised (const ([] : Clause Nat)))

private theorem links_poly : ComputableInPolyTime (fun p : Nat × (Clause Nat × Nat) => blockLinks p.1 p.2)
    encMeta encCNF :=
  mapWithInput (f := fun (p : Nat × (Clause Nat × Nat)) k => link p.1 p.2 k)
    (range.comp (fst encUnary encIndexed)) link_poly

private theorem chain_poly : ComputableInPolyTime (fun p : Nat × (Clause Nat × Nat) => chain p.1 p.2.2) encMeta (encList encEqn) := by
  let width := fst encUnary encIndexed
  let begin := prefixVar_poly.comp (id'.prod (const 0))
  let finish := prefixVar_poly.comp (id'.prod width)
  have zero := encAffineEquation_mk_polyTime encNat (cons' begin (const ([] : List Nat))) (const false)
  have one := encAffineEquation_mk_polyTime encNat (cons' finish (const ([] : List Nat))) (const true)
  have steps := mapWithInput (f := fun (p : Nat × (Clause Nat × Nat)) k => advanceRow p.1 p.2.2 k)
    (range.comp width) advance_poly
  exact cons' zero (cons' one steps)

abbrev encInput := encPair encUnary encCNF

section EncodeMachine

attribute [local irreducible] chain blockLinks

theorem encode_uniform_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => encode p.1 p.2) encInput encQuery := by
  let indexed := (zipIdx encRow).comp (snd encUnary encCNF)
  let context := fst encInput encIndexed
  let each := snd encInput encIndexed
  have read : ComputableInPolyTime (fun p : (Nat × CNF Nat) × (Clause Nat × Nat) => (p.1.1,p.2))
      (encPair encInput encIndexed) encMeta := ((fst encUnary encCNF).comp context).prod each
  have rowBlock : ComputableInPolyTime (fun p : (Nat × CNF Nat) × (Clause Nat × Nat) => chain p.1.1 p.2.2)
      (encPair encInput encIndexed) (encList encEqn) := (chain_poly.comp read).of_enc_eq (fun _ => rfl)
  have linkBlock : ComputableInPolyTime (fun p : (Nat × CNF Nat) × (Clause Nat × Nat) => blockLinks p.1.1 p.2)
      (encPair encInput encIndexed) (encList encRow) := (links_poly.comp read).of_enc_eq (fun _ => rfl)
  have rows := flatMapWithInput (encB := encEqn)
    (f := fun (p : Nat × CNF Nat) (i : Clause Nat × Nat) => chain p.1 i.2) indexed rowBlock
  have clauses := flatMapWithInput (encB := encRow)
    (f := fun (p : Nat × CNF Nat) (i : Clause Nat × Nat) => blockLinks p.1 i) indexed linkBlock
  exact (rows.prod clauses).of_enc_eq (fun _ => rfl)

end EncodeMachine

theorem encode_poly (r : Nat) : ComputableInPolyTime (encode r) encCNF encQuery := by
  have fixed : ComputableInPolyTime (fun f : CNF Nat => (r,f)) encCNF encInput := (const r).prod id'
  exact (encode_uniform_poly.comp fixed).of_enc_eq (fun _ => rfl)

private abbrev encProject := encPair encInput encCNF
private abbrev encCandidate := encPair encProject encIndexed

theorem projected_poly : ComputableInPolyTime (fun p : (Nat × CNF Nat) × CNF Nat => projected p.1.1 p.1.2 p.2)
    encProject encCNF := by
  let state := fst encInput encCNF
  let ctx := fst encProject encIndexed
  let atSlot := fst encCandidate encUnary
  let k := snd encCandidate encUnary
  let args := (atSlot.fst'.fst'.fst'.prod atSlot.snd').prod k
  have present := contains atSlot.fst'.snd' (link_poly.comp args)
  have complete : ComputableInPolyTime
      (fun p : ((Nat × CNF Nat) × CNF Nat) × (Clause Nat × Nat) => full p.1.1.1 p.1.2 p.2) encCandidate encBool :=
    allWithInput (test := fun (p : ((Nat × CNF Nat) × CNF Nat) × (Clause Nat × Nat)) k =>
      p.1.2.contains (link p.1.1.1 p.2 k)) (range.comp ctx.fst'.fst') present
  have entries := (zipIdx encRow).comp state.snd'
  have kept := filterWithInput (test := fun (p : (Nat × CNF Nat) × CNF Nat) i => full p.1.1 p.2 i) entries complete
  exact (map (fst encRow encUnary)).comp kept

theorem projected_full (r : Nat) (f : CNF Nat) : projected r f (encode r f).2 = f := by
  have ready p (hp : p ∈ f.zipIdx) : full r (encode r f).2 p = true := by
    apply (full_exact _ _ _).mpr
    intro k hk
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem (List.mem_range.mpr hk)⟩
  rw [projected,List.filter_eq_self.mpr ready,List.zipIdx_map_fst]

theorem encode_sat {r : Nat} (wide : 3≤r) {f : CNF Nat} (valid : ∀ c ∈ f, 0<c.length ∧ c.length≤3) :
    AffineClauseVolume.Satisfiable (encode r f) ↔ f.Satisfiable := by
  have identical : (encode r f).2 ⊆ (encode r f).2 := fun _ mem => mem
  constructor
  · rintro ⟨a,ha,links⟩
    refine ⟨a ∘ sourceVar,?_⟩
    rw [← projected_full r f]
    exact (pointwise wide valid identical _).mp ⟨a,rfl,ha,links⟩
  · rintro ⟨a,ha⟩
    have projectedModel : (projected r f (encode r f).2).eval a = true := by simpa only [projected_full] using ha
    obtain ⟨w,_,board,links⟩ := (pointwise wide valid identical _).mpr projectedModel
    exact ⟨w,board,links⟩

private def impossible : CNF Nat := [[(0,true)],[(0,false)]]

private theorem impossible_unsat : ¬ impossible.Satisfiable := by
  rintro ⟨a,model⟩
  cases h : a 0 <;> simp [impossible,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at model

def prepare (budget : Nat) (f : CNF Nat) : Query :=
  if admissible f then encode (budget+3) f else encode (budget+3) impossible

theorem prepare_uniform_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => prepare p.1 p.2) encInput encQuery := by
  let formula := snd encUnary encCNF
  let width := unary_add' (fst encUnary encCNF) (const 3)
  have good : ComputableInPolyTime (fun p : Nat × CNF Nat => (p.1+3,p.2)) encInput encInput :=
    width.prod formula
  have bad : ComputableInPolyTime (fun p : Nat × CNF Nat => (p.1+3,impossible)) encInput encInput :=
    width.prod (const impossible)
  have run := (admissible_poly.comp formula).ite (encode_uniform_poly.comp good) (encode_uniform_poly.comp bad)
  exact run.of_enc_eq (fun _ => rfl)

theorem prepare_poly (budget : Nat) : ComputableInPolyTime (prepare budget) encCNF encQuery := by
  have fixed : ComputableInPolyTime (fun f : CNF Nat => (budget,f)) encCNF encInput := (const budget).prod id'
  exact prepare_uniform_poly.comp fixed

theorem prepare_sat (budget : Nat) (f : CNF Nat) : AffineClauseVolume.Satisfiable (prepare budget f) ↔ f ∈ ThreeSAT := by
  by_cases ok : admissible f = true
  · have each := (admissible_iff f).mp ok
    have width c (hc : c ∈ f) := (each c hc).2
    change AffineClauseVolume.Satisfiable (prepare budget f) ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
    rw [prepare,ite_eq_left ok,encode_sat (r := budget+3) (by omega) each]
    exact (and_iff_right width).symm
  · have no : f ∉ ThreeSAT := by
      rintro ⟨width,⟨a,holds⟩⟩
      apply ok
      exact (admissible_iff f).mpr fun c hc => ⟨by
        cases c with
        | nil => have bad := (CNF.eval_eq_true_iff ..).mp holds [] hc; simp at bad
        | cons => simp,width c hc⟩
    have valid : ∀ c ∈ impossible, 0<c.length ∧ c.length≤3 := by
      intro c hc
      simp [impossible] at hc
      rcases hc with rfl | rfl <;> decide
    rw [prepare,ite_eq_right ok,encode_sat (r := budget+3) (by omega) valid]
    exact iff_of_false impossible_unsat no

def Limited (budget : Nat) (q : Query) : Prop :=
  (∀ e ∈ q.1, e.vars.length ≤ 3) ∧ (∀ c ∈ q.2, c.length = 2) ∧ Blind q budget

theorem prepare_limited (budget : Nat) (f : CNF Nat) : Limited budget (prepare budget f) := by
  have fit (g : CNF Nat) : Limited budget (encode (budget+3) g) :=
    ⟨(widths _ _).1,(widths _ _).2,encode_blind _ _ (by omega) g⟩
  unfold prepare
  split <;> exact fit _

def LimitedSAT (budget : Nat) : Set Query := {q | Limited budget q ∧ AffineClauseVolume.Satisfiable q}

theorem bounded_learning_hard (budget : Nat) : NPHard encQuery (LimitedSAT budget) := ThreeSAT_npComplete.2.trans
  ⟨prepare budget,prepare_poly budget,fun f => ⟨fun yes => ⟨prepare_limited budget f,(prepare_sat budget f).mpr yes⟩,
    fun accepted => (prepare_sat budget f).mp accepted.2⟩⟩

theorem P_eq_NP_of_total_solver (budget : Nat) (ask : Query → Bool) (fast : ComputableInPolyTime ask encQuery encBool)
    (exactOn : ∀ q, Limited budget q → (ask q = true ↔ AffineClauseVolume.Satisfiable q))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ prepare budget)
    (fast.comp (prepare_poly budget))
    (fun f => (exactOn _ (prepare_limited budget f)).trans (prepare_sat budget f)) enc

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.encode_uniform_poly
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.projected_poly
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.bounded_learning_hard
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.P_eq_NP_of_total_solver
