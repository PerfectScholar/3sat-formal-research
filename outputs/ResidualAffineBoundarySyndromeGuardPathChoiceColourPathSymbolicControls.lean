import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathSymbolicNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def off : Signal := (none,true)

def signal (l : Literal Nat) : Signal := (some l.1,l.2)

def literalCell (l : Literal Nat) : Cell := (off,signal l)

def fromCNF (f : CNF Nat) : Query := ([],f.map (fun c => c.map literalCell))

theorem literal_track (a : Assignment) (c : Clause Nat) :
    keeps a (c.map literalCell) = c.eval a := by
  rw [keeps_iff_mismatch]
  induction c with
  | nil => rfl
  | cons l rest ih =>
    change ((read a off != read a (signal l)) || mismatches a (rest.map literalCell)) = _
    have bit : (read a off != read a (signal l)) = l.eval a := by
      obtain ⟨v,s⟩ := l
      cases h : a v <;> cases s <;> simp [read,off,signal,Literal.eval,h]
    rw [bit,ih,Clause.eval_cons]

theorem fromCNF_pointwise (f : CNF Nat) (a : Assignment) :
    Holds (fromCNF f) a ↔ f.eval a = true := by
  simp only [Holds,fromCNF,AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,true_and,
    List.forall_mem_map,literal_track,CNF.eval_eq_true_iff]

theorem fromCNF_exact (f : CNF Nat) : Satisfiable (fromCNF f) ↔ f.Satisfiable :=
  exists_congr (fromCNF_pointwise f)

theorem fromCNF_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∀ t ∈ (fromCNF f).2,t.length ≤ 3 := by
  intro t used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  simpa using width c hc

theorem fromCNF_poly : ComputableInPolyTime fromCNF encCNF encRequest := by
  let N := encNat
  let B := encBool
  let S := encPair (encOption N) B
  let L := BatchBinary.encLit
  have expr : ComputableInPolyTime signal L S :=
    ((optionSome N).comp (fst N B)).prod (snd N B)
  have cell : ComputableInPolyTime literalCell L (encPair S S) := (const off).prod expr
  exact (const (encOut := encSystem) []).prod (map (map cell))

theorem P_eq_NP_of_bank_solver (solve : Query → Bool) (time : ComputableInPolyTime solve encRequest encBool)
    (correct : ∀ q : Query,q.1 = [] → (∀ t ∈ q.2,t.length ≤ 3) →
      (solve q = true ↔ Satisfiable q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  have base : ComputableInPolyTime (fun f : CNF Nat => solve (fromCNF f)) encCNF encBool :=
    time.comp fromCNF_poly
  let R := BatchBinary.encRow
  let L := BatchBinary.encLit
  have width : ComputableInPolyTime (fun f : CNF Nat => f.all (fun c => decide (c.length ≤ 3))) encCNF encBool :=
    allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 3)) id'
      (unary_le' ((length_list L).comp (snd encCNF R)) (const (encOut := encUnary) 3))
  refine mem_P.mpr ⟨_,bool_and' width base,fun f => ?_⟩
  change ((∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable) ↔
    (f.all (fun c => decide (c.length ≤ 3)) && solve (fromCNF f)) = true
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact and_congr_right fun small =>
    ((correct (fromCNF f) rfl (fromCNF_width small)).trans (fromCNF_exact f)).symm

def cascade (lastSign : Bool) : Query :=
  ([],[[literalCell (0,true)],
    [literalCell (0,false),literalCell (1,true)],
    [literalCell (0,false),literalCell (1,lastSign)]])

theorem cascade_first_pass :
    (RankOneClosure.step (compile (cascade true))).2.length = 2 ∧
    (RankOneClosure.step (compile (cascade false))).2.length = 2 := by decide +kernel

theorem cascade_second_pass :
    (RankOneClosure.step (RankOneClosure.step (compile (cascade true)))).2 = [] ∧
    (RankOneClosure.step (RankOneClosure.step (compile (cascade false)))).2 = [] := by decide +kernel

theorem cascade_verdicts : attempt (cascade true) = some true ∧ attempt (cascade false) = some false := by
  decide +kernel

theorem opposite_rows_share : (keys (cascade false).2).length = 2 := by decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic
