import ResidualRelativePositiveBoundaryBarrier

namespace CanonicalResidual.RelativePositiveBoundary.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PositiveBoundary (Packets)
open SameScopeTrim (Names)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
abbrev encQuery := encPair C Ps

set_option maxHeartbeats 1700000

private theorem pos_poly : ComputableInPolyTime pos N N := by unfold pos; fun_prop
private theorem neg_poly : ComputableInPolyTime neg N N := by unfold neg; fun_prop

private theorem row_poly : ComputableInPolyTime row N R :=
  cons' (pos_poly.prod (const true)) (cons' (neg_poly.prod (const true)) (const []))

private theorem both_poly : ComputableInPolyTime both N Ns :=
  cons' pos_poly (cons' neg_poly (const []))

private theorem opposite_poly : ComputableInPolyTime opposite L N :=
  (snd N B).ite (neg_poly.comp (fst N B)) (pos_poly.comp (fst N B))

theorem frame_poly : ComputableInPolyTime frame C C :=
  (map row_poly).comp (CNF.computableInPolyTime_distinctVars N)

theorem demands_poly : ComputableInPolyTime demands C Ps :=
  listAppend' (listAppend' (const flags) ((map both_poly).comp (CNF.computableInPolyTime_distinctVars N)))
    (map (map opposite_poly))

theorem from_formula_poly : ComputableInPolyTime fromFormula C encQuery :=
  frame_poly.prod demands_poly

def widthOK (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

theorem width_ok_exact (f : CNF Nat) : widthOK f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by
  simp [widthOK,List.all_eq_true]

def prepare (f : CNF Nat) : CNF Nat := if widthOK f then f else [[]]

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  (computableInPolyTime_all_length_le 3).ite id' (const [[]])

theorem prepare_width (f : CNF Nat) : ∀ c ∈ prepare f,c.length ≤ 3 := by
  unfold prepare
  split
  · rename_i ok
    exact (width_ok_exact f).mp ok
  · intro c used
    obtain rfl := List.mem_singleton.mp used
    decide

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f ∈ ThreeSAT := by
  unfold prepare
  split
  · rename_i ok
    exact (and_iff_right ((width_ok_exact f).mp ok)).symm
  · rename_i invalid
    constructor
    · rintro ⟨a,bad⟩
      simp at bad
    · intro good
      exact (invalid ((width_ok_exact f).mpr good.1)).elim

def source (f : CNF Nat) : Query := fromFormula (prepare f)

theorem source_poly : ComputableInPolyTime source C encQuery := from_formula_poly.comp prepare_poly

theorem source_exact (f : CNF Nat) : HasSummary (source f) ↔ f ∉ ThreeSAT :=
  (summary_iff_unsat _).trans (not_congr (prepare_sat f))

def Restricted (q : Query) : Prop :=
  (∃ ns : Names,ns.Nodup ∧ q.1 = ns.map row) ∧
    (∀ p ∈ q.2,p.length ≤ 3) ∧ ∃ a,Models q a

theorem source_restricted (f : CNF Nat) : Restricted (source f) :=
  ⟨⟨(prepare f).distinctVars,(prepare f).nodup_distinctVars,rfl⟩,demands_width (prepare_width f),
    ⟨_,easy_model (prepare f)⟩⟩

def RestrictedSummary : Set Query := {q | Restricted q ∧ HasSummary q}

theorem restricted_summary_coNP_hard : coNPHard encQuery RestrictedSummary :=
  ThreeSAT_npHard.compl.trans
    ⟨source,source_poly,fun f => ((and_iff_right (source_restricted f)).trans (source_exact f)).symm⟩

theorem P_eq_NP_of_promised_decider (ask : Query → Bool)
    (native : ComputableInPolyTime ask encQuery B)
    (exactOn : ∀ q,Restricted q → (ask q = true ↔ HasSummary q))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  refine PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !ask (source f))
    (bool_not.comp (native.comp source_poly)) (fun f => ?_) enc
  rw [Bool.not_eq_true']
  have eq := (exactOn (source f) (source_restricted f)).trans (source_exact f)
  classical
  cases got : ask (source f) <;> simp_all

end CanonicalResidual.RelativePositiveBoundary.Barrier
