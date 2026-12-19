import ResidualAffinePhaseMaskSharedCoverSolve
import ResidualAffineWidthTwoNative

/-! Stream the complement of a union of affine denials. Coalesce equal
intersections at each step rather than precomputing them for all subsets. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (deny deny_exact)
open AffineRelativeBasis (holds_append)

abbrev Entry := Equations × Int
abbrev Table := List Entry

def implies (p : Equations × Equations) : Bool :=
  p.2.all (fun e => AffineWidthTwo.implies (p.1,e))

theorem implies_exact (F G : Equations) :
    implies (F,G) = true ↔ ∀ a, F.Holds a → G.Holds a := by
  simp only [implies,List.all_eq_true,AffineWidthTwo.implies_exact]
  exact ⟨fun h a hf e he => h e he a hf,fun h e he a hf => h a hf e he⟩

def same (F G : Equations) : Bool := implies (F,G) && implies (G,F)

theorem same_exact (F G : Equations) :
    same F G = true ↔ ∀ a, F.Holds a ↔ G.Holds a := by
  simp only [same,Bool.and_eq_true,implies_exact]
  exact ⟨fun ⟨h,k⟩ a => ⟨h a,k a⟩,fun h => ⟨fun a => (h a).mp,fun a => (h a).mpr⟩⟩

@[simp] theorem same_self (F : Equations) : same F F = true :=
  (same_exact ..).mpr fun _ => Iff.rfl

theorem same_trans {F G H : Equations} (fg : same F G = true) (gh : same G H = true) :
    same F H = true :=
  (same_exact ..).mpr fun a => ((same_exact ..).mp fg a).trans ((same_exact ..).mp gh a)

def coefficient (ts : Table) (F : Equations) : Int :=
  (ts.map fun t => if same t.1 F then t.2 else 0).sum

def representatives (ts : Table) : List Equations :=
  (ts.map Prod.fst).eraseDupsBy same

def regroup (ts : Table) : Table :=
  (representatives ts).map fun F => (F,coefficient ts F)

def nonzero (t : Entry) : Bool := decide (t.2 ≠ 0)

def normalize (ts : Table) : Table := (regroup ts).filter nonzero

noncomputable def indicator (F : Equations) (a : Assignment) : Int := by
  classical exact if F.Holds a then 1 else 0

noncomputable def value (a : Assignment) (ts : Table) : Int :=
  (ts.map fun t => indicator t.1 a * t.2).sum

private theorem indicator_same {F G : Equations} (agree : same F G = true) (a : Assignment) :
    indicator F a = indicator G a := by
  classical
  simp only [indicator, (same_exact ..).mp agree a]

private def others (F : Equations) (ts : Table) : Table :=
  ts.filter fun t => same t.1 F = false

private theorem coefficient_others {F G : Equations} (apart : same G F = false) (ts : Table) :
    coefficient (others F ts) G = coefficient ts G := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases cut : same t.1 F with
    | false =>
      simp only [others,List.filter_cons,cut,decide_true,ite_true,coefficient,List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
    | true =>
      have miss : same t.1 G = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        have back : same G t.1 = true := (same_exact ..).mpr fun a => ((same_exact ..).mp hit a).symm
        exact Bool.false_ne_true (apart.symm.trans (same_trans back cut))
      simpa [others,coefficient,cut,miss] using ih

private theorem representatives_cons (t : Entry) (ts : Table) :
    representatives (t::ts) = t.1 :: representatives (others t.1 ts) := by
  simp only [representatives,List.map_cons,List.eraseDupsBy_cons,others,List.filter_map,Function.comp_def]

private theorem representatives_from (ts : Table) {F : Equations} (h : F ∈ representatives ts) :
    ∃ t ∈ ts, t.1 = F := by
  exact List.mem_map.mp ((List.eraseDupsBy_sublist _).subset h)

private theorem partition_value (F : Equations) (ts : Table) (a : Assignment) :
    value a ts = indicator F a * coefficient ts F + value a (others F ts) := by
  induction ts with
  | nil => simp [value,coefficient,others]
  | cons t ts ih =>
    cases hit : same t.1 F with
    | false =>
      simp only [value,coefficient,others,List.filter_cons,hit,decide_true,ite_true,Bool.false_eq_true,ite_false,
        List.map_cons,List.sum_cons,zero_add] at ih ⊢
      omega
    | true =>
      simp only [value,coefficient,others,List.filter_cons,hit,Bool.true_eq_false,decide_false,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons] at ih ⊢
      rw [indicator_same hit,mul_add]
      omega

theorem regroup_value (a : Assignment) (ts : Table) : value a (regroup ts) = value a ts := by
  match ts with
  | [] => rfl
  | t::ts =>
    have small : (others t.1 ts).length ≤ ts.length := List.length_filter_le _ _
    have ih := regroup_value a (others t.1 ts)
    have tail : (representatives (others t.1 ts)).map (fun F => (F,coefficient (t::ts) F)) =
        (representatives (others t.1 ts)).map (fun F => (F,coefficient (others t.1 ts) F)) := by
      apply List.map_congr_left
      intro F used
      obtain ⟨u,hu,rfl⟩ := representatives_from _ used
      have apart : same u.1 t.1 = false := by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hu).2
      have coeff := coefficient_others (F := t.1) (G := u.1) apart ts
      have back : same t.1 u.1 = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        have rev := (same_exact u.1 t.1).mpr fun a => ((same_exact ..).mp hit a).symm
        exact Bool.false_ne_true (apart.symm.trans rev)
      have first : coefficient (t::ts) u.1 = coefficient ts u.1 := by simp [coefficient,back]
      rw [first,coeff]
    have rest : others t.1 (t::ts) = others t.1 ts := by simp [others]
    unfold regroup
    rw [representatives_cons,List.map_cons,tail]
    change indicator t.1 a * coefficient (t::ts) t.1 + value a (regroup (others t.1 ts)) = _
    rw [ih,partition_value t.1 (t::ts) a,rest]
termination_by ts.length

theorem normalize_value (a : Assignment) (ts : Table) : value a (normalize ts) = value a ts := by
  have zeroes (ps : Table) : value a (ps.filter nonzero) = value a ps := by
    induction ps with
    | nil => rfl
    | cons t ps ih =>
      unfold value at ih
      by_cases h : t.2 = 0 <;> simp [nonzero,h,value,ih]
  exact (zeroes _).trans (regroup_value ..)

def intersection (c : Row) (t : Entry) : Entry := (deny c ++ t.1,-t.2)

def live (t : Entry) : Bool := XORSAT.solve t.1

def step (ts : Table) (c : Row) : Table :=
  normalize (ts ++ ((ts.map (intersection c)).filter live))

private theorem live_value (a : Assignment) (ts : Table) : value a (ts.filter live) = value a ts := by
  classical
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : live t with
    | true =>
      unfold value at ih
      simp [value,h,ih]
    | false =>
      have dead : ¬ t.1.Holds a := fun on => Bool.false_ne_true
        (h.symm.trans ((XORSAT.solve_eq_true_iff _).mpr ⟨a,on⟩))
      simpa [value,h,indicator,dead] using ih

theorem step_value (a : Assignment) (ts : Table) (c : Row) :
    value a (step ts c) = if c.eval a = true then value a ts else 0 := by
  classical
  rw [step,normalize_value]
  have add (vs : Table) : value a (ts ++ vs) = value a ts + value a vs := by simp [value]
  rw [add,live_value]
  have mul (ps : Table) :
      value a (ps.map (intersection c)) = -(indicator (deny c) a * value a ps) := by
    induction ps with
    | nil => simp [value]
    | cons p ps ih =>
      have meet : indicator (deny c ++ p.1) a = indicator (deny c) a * indicator p.1 a := by
        simp only [indicator,holds_append]
        split_ifs <;> simp_all
      change indicator (deny c ++ p.1) a * -p.2 + value a (ps.map (intersection c)) = _
      rw [meet,ih]
      change _ = -(indicator (deny c) a * (indicator p.1 a * p.2 + value a ps))
      ring
  rw [mul]
  cases h : c.eval a <;> simp [indicator,deny_exact,h]

def start (F : Equations) : Table := [(F,1)]

def run (F : Equations) (f : CNF Nat) : Table := f.foldl step (start F)

theorem fold_value (a : Assignment) (ts : Table) (f : CNF Nat) :
    value a (f.foldl step ts) = if f.eval a = true then value a ts else 0 := by
  induction f generalizing ts with
  | nil => simp [CNF.eval_nil]
  | cons c cs ih =>
    rw [List.foldl_cons,ih,step_value,CNF.eval_cons]
    cases c.eval a <;> cases CNF.eval a cs <;> rfl

theorem run_value (a : Assignment) (F : Equations) (f : CNF Nat) :
    value a (run F f) = if f.eval a = true then indicator F a else 0 := by
  rw [run,fold_value]
  simp [start,value]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
