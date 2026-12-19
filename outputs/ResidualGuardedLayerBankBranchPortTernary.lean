import ResidualGuardedLayerBankBranchPortTable
import ResidualGuardedLayerBankHardness

/-! Each distinct-name source clause has a total, zero-repair local table.
Materializing its rejected words recovers its single ternary veto. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary

open Cslib.Logic.PL Cslib.Complexity
open ClosedComponentSqueeze (assignments assignments_count assignments_of_fits)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open SameScopeTrim (value)

set_option maxHeartbeats 1600000

def factor (r : Clause Nat) : Request := (planAtom (singletonPlan r),r.map Prod.fst)

def table3 (p : Request) : Table :=
  (assignments 3 p.2).map (fun w => (forbid p.2 w,probe 0 p w))

private def Supported (q : Query) (r : Clause Nat) : Prop := q.1 = [] ∧ guardList q.2 ⊆ r

theorem singleton_flat (r : Clause Nat) : (singletonPlan r).flatten = r := by
  induction r with
  | nil => rfl
  | cons l ls ih => simpa [singletonPlan] using congrArg (l :: ·) ih

private theorem origin_retain {p : Plan} {bad l : Literal Nat} (found : l ∈ (retain p bad).flatten) :
    l ∈ p.flatten := by
  obtain ⟨s,used,here⟩ := List.mem_flatten.mp found
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
  exact List.mem_flatten.mpr ⟨r,(List.mem_filter.mp seen).1,(List.mem_filter.mp here).1⟩

private theorem supported_cut {q : Query} {r : Clause Nat} (good : Supported q r) (l : Literal Nat) :
    Supported (cut q l) r := by
  refine ⟨by simp [cut,retain,good.1],?_⟩
  intro x used
  obtain ⟨p,listed,here⟩ := List.mem_flatMap.mp used
  obtain ⟨prior,was,rfl⟩ := List.mem_map.mp listed
  exact good.2 (List.mem_flatMap.mpr ⟨prior,was,origin_retain here⟩)

private theorem supported_condition {q : Query} {r : Clause Nat} (good : Supported q r) (ps : Clause Nat) :
    Supported (condition q ps) r := by
  induction ps generalizing q with
  | nil => exact good
  | cons l ls ih => exact ih (supported_cut good l)

private theorem supported_normalize {q : Query} {r : Clause Nat} (good : Supported q r) :
    Supported (normalize q) r := by
  refine ⟨good.1,?_⟩
  intro l used
  obtain ⟨p,listed,here⟩ := List.mem_flatMap.mp used
  obtain ⟨prior,was,rfl⟩ := List.mem_map.mp listed
  obtain ⟨t,kept,hit⟩ := List.mem_flatten.mp here
  have cand : t ∈ candidates prior := (List.mem_filter.mp kept).1
  obtain ⟨raw,rawIn,rfl⟩ := List.mem_map.mp ((List.mem_filter.mp cand).1)
  exact good.2 (List.mem_flatMap.mpr ⟨prior,was,List.mem_flatten.mpr ⟨raw,rawIn,List.mem_dedup.mp hit⟩⟩)

private theorem supported_factor (r : Clause Nat) : Supported (factor r).1 r := by
  refine ⟨rfl,?_⟩
  change guardList [singletonPlan r] ⊆ r
  simp [guardList,singleton_flat]

theorem factor_probe_total {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) (w : Word) :
    ∃ b,probe 0 (factor r) w = some b := by
  let q := condition (factor r).1 (pins (factor r).2 w)
  have all := supported_normalize (supported_condition (supported_factor r) (pins (factor r).2 w))
  obtain ⟨m,ready⟩ := local_orientation distinct
  have guard : ∀ l ∈ r,l.eval m = true := by
    simpa [guardList,singleton_flat] using ready.2
  apply (Board.solve_iff 0 q).mpr
  refine ⟨[],le_rfl,m,?_⟩
  rw [erase_nil]
  have vacant : (normalize q).1 = [] := all.1
  exact ⟨by simp [PolarityChange.formula,vacant,CNF.IsHorn],fun l used => guard l (all.2 used)⟩

theorem factor_extends (r : Clause Nat) (a : Assignment) :
    Extends (factor r).1 (factor r).2 a ↔ r.eval a = true := by
  constructor
  · rintro ⟨b,same,w⟩
    have model := (singleton_cut r b).mp (w.2 _ (List.mem_singleton_self _))
    have eq := Clause.eval_congr (τ := a) (fun l hl => same l.1 (List.mem_map_of_mem hl))
    exact eq.symm ▸ model
  · intro yes
    exact ⟨a,fun _ _ => rfl,rfl,fun _ used => by
      obtain rfl := List.mem_singleton.mp used
      exact (singleton_cut r a).mpr yes⟩

theorem factor_probe {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) (w : Word) :
    probe 0 (factor r) w = some (r.eval (value (factor r).2 w)) := by
  obtain ⟨b,hit⟩ := factor_probe_total distinct w
  have eq : b = r.eval (value (factor r).2 w) := Bool.eq_iff_iff.mpr ((probe_exact hit).trans (factor_extends ..))
  exact eq ▸ hit

theorem table3_size {r : Clause Nat} (width : r.length = 3) : (table3 (factor r)).length = 8 := by
  have fits : (factor r).2.length ≤ 3 := by simp [factor,width]
  simpa [table3,factor,width] using assignments_count fits

theorem table3_decided {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) :
    ∀ row ∈ table3 (factor r),row.2.isSome = true := by
  intro row used
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
  simp [factor_probe distinct]

private theorem eval_value {ns : Names} (a : Assignment) {v : Nat} (used : v ∈ ns) :
    value ns (ns.map a) v = a v := by
  simp [value,List.idxOf_lt_length_iff.2 used]

def falsifier (r : Clause Nat) (v : Nat) : Bool := !(r.contains (v,true))

theorem falsifier_rejects {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) :
    r.eval (falsifier r) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨⟨v,bit⟩,here,good⟩ := (Clause.eval_eq_true_iff ..).mp yes
  cases bit with
  | true => simp [falsifier,here] at good
  | false =>
    have found : (v,true) ∈ r := by simpa [falsifier] using good
    have eq := List.inj_on_of_nodup_map distinct found here rfl
    exact Bool.false_ne_true ((congrArg Prod.snd eq).symm)

theorem reject_word_row (r : Clause Nat) (w : Word) (no : r.eval (value (factor r).2 w) = false) :
    forbid (factor r).2 w = r := by
  let a := value (factor r).2 w
  simp only [forbid,pins,List.map_map,factor]
  change (r.map (fun l => (l.1,!a l.1))) = r
  conv_rhs => rw [← List.map_id r]
  apply List.map_congr_left
  intro l used
  have rejected : a l.1 = !l.2 := (Clause.eval_eq_false_iff _ _).mp no l used
  exact Prod.ext rfl (by change (!a l.1) = l.2; simp [rejected])

private theorem upper_all {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) {row : Clause Nat}
    (used : row ∈ upper (table3 (factor r))) : row = r := by
  obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨inside,bad⟩ := List.mem_filter.mp listed
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp inside
  have no := Option.some.inj ((factor_probe distinct w).symm.trans (beq_iff_eq.mp bad))
  exact reject_word_row r w no

private theorem upper_contains {r : Clause Nat} (width : r.length ≤ 3) (distinct : (r.map Prod.fst).Nodup) :
    r ∈ upper (table3 (factor r)) := by
  let ns := (factor r).2
  let w := ns.map (falsifier r)
  have fit : ns.length ≤ 3 := by simpa [ns,factor] using width
  have listed : w ∈ assignments 3 ns := by rw [assignments_of_fits fit,mem_bitWords]; simp [w]
  have eq : r.eval (value ns w) = r.eval (falsifier r) :=
    Clause.eval_congr (fun l hl => eval_value (falsifier r) (List.mem_map_of_mem hl))
  have no := eq.trans (falsifier_rejects distinct)
  have row : forbid ns w = r := reject_word_row r w no
  have entry : (forbid ns w,probe 0 (factor r) w) ∈ table3 (factor r) := List.mem_map_of_mem listed
  have tested : probe 0 (factor r) w = some false := (factor_probe distinct w).trans (congrArg some no)
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨entry,by simp [tested]⟩,row⟩

private theorem one_distinct {a : Clause Nat} {rs : CNF Nat} (used : a ∈ rs) (only : ∀ r ∈ rs,r = a) :
    rs.dedup = [a] := by
  have h := List.mem_dedup.mpr used
  cases eq : rs.dedup with
  | nil => rw [eq] at h; exact (List.not_mem_nil h).elim
  | cons r tail =>
    have first : r = a := only r (List.mem_dedup.mp (eq.symm ▸ List.mem_cons_self))
    have nodup : (r::tail).Nodup := eq ▸ List.nodup_dedup _
    cases tail with
    | nil => simp [first]
    | cons t tail =>
      have second : t = a := only t (List.mem_dedup.mp (eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      exact ((List.nodup_cons.mp nodup).1 (by simp [first,second])).elim

theorem one_ternary_veto {r : Clause Nat} (width : r.length ≤ 3) (distinct : (r.map Prod.fst).Nodup) :
    (upper (table3 (factor r))).dedup = [r] :=
  one_distinct (upper_contains width distinct) (fun _ => upper_all distinct)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary
