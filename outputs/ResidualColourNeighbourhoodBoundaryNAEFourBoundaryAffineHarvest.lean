import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffine

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)

set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

abbrev Board := XORSAT.System × Formula
abbrev Job := Board × Pins

def BoardSat (s : Board) : Prop := ∃ a : Nat → Bool, s.1.Holds a ∧ s.2.evalNAE a = true

def avoid (names s : Names) : Bool := s.all (fun v => !(names.contains v))

def pool (j : Job) : List Names :=
  (selected (j.1.2,j.2)).filter (avoid (XORSAT.labels j.1.1))

theorem pool_data {j : Job} {s : Names} (used : s ∈ pool j) :
    s ∈ regions (j.1.2,j.2) ∧ OneBoundary.fits s = true ∧
      ∀ v ∈ s, v ∉ XORSAT.labels j.1.1 := by
  obtain ⟨chosen,clear⟩ := List.mem_filter.mp used
  obtain ⟨region,small⟩ := List.mem_filter.mp chosen
  exact ⟨region,small,fun v hit => by simpa using List.all_eq_true.mp clear v hit⟩

def table (q : Query) (ns : List Names) : List Phase := phases.filter (permits q ns)

def install (j : Job) (ns : List Names) (code : List Spec) : Board :=
  (j.1.1 ++ render j.2 code,outsideRows j.1.2 (privateNames ns))

def inspect (j : Job) : Option Board :=
  let chosen := pool j
  if ordered j.2 && !chosen.isEmpty then
    (decode (table (j.1.2,j.2) chosen)).map (install j chosen)
  else none

theorem inspect_data {j : Job} {t : Board} (found : inspect j = some t) :
    ordered j.2 = true ∧ pool j ≠ [] ∧
      ∃ rows, decode (table (j.1.2,j.2) (pool j)) = some rows ∧ t = install j (pool j) rows := by
  by_cases ok : (ordered j.2 && !(pool j).isEmpty) = true
  · have gate : ordered j.2 = true ∧ pool j ≠ [] := by simpa using ok
    have h : (decode (table (j.1.2,j.2) (pool j))).map (install j (pool j)) = some t := by
      simpa only [inspect,ok,ite_true] using found
    obtain ⟨rows,known,output⟩ := Option.map_eq_some_iff.mp h
    exact ⟨gate.1,gate.2,rows,known,output.symm⟩
  · simp only [inspect,ok,ite_false,reduceCtorEq] at found

theorem private_off_board {j : Job} {x : Nat} (inside : x ∈ privateNames (pool j)) :
    x ∉ XORSAT.labels j.1.1 := by
  obtain ⟨s,hs,used⟩ := mem_private.mp inside
  exact (pool_data hs).2.2 x used

theorem inspect_projection {j : Job} {rows : List Spec} (sorted : ordered j.2 = true)
    (found : decode (table (j.1.2,j.2) (pool j)) = some rows) (a : Nat → Bool) :
    (render j.2 rows).Holds a ↔
      ∃ b : Nat → Bool, (∀ x ∉ privateNames (pool j), b x = a x) ∧
        (localRows j.1.2 (privateNames (pool j))).evalNAE b = true := by
  rw [render_exact,decode_exact found]
  have phaseMatch : phase j.2 a ∈ table (j.1.2,j.2) (pool j) ↔
      ∀ s ∈ pool j, atPhase (localRows j.1.2 s) j.2 (phase j.2 a) := by
    rw [table,List.mem_filter,permits,List.all_eq_true,and_iff_right (mem_phases _)]
    exact forall_congr' (fun s => forall_congr' (fun used =>
      arm_accepts_exact sorted (pool_data used).1 (pool_data used).2.1 _))
  exact phaseMatch.trans (arms_exact (j.1.2,j.2) (pool j) (fun _ used => (pool_data used).1) a)

private theorem held_agrees {j : Job} {a b : Nat → Bool}
    (off : ∀ x ∉ privateNames (pool j), b x = a x) : j.1.1.Holds b ↔ j.1.1.Holds a := by
  apply forall_congr'
  intro e
  apply imp_congr_right
  intro used
  have equal : e.vars.map b = e.vars.map a := List.map_congr_left fun x h =>
    off x (fun hidden => private_off_board hidden (XORSAT.mem_labels.mpr ⟨e,used,h⟩))
  simp only [AffineEquation.Holds,equal]

private theorem outside_agrees {j : Job} {a b : Nat → Bool}
    (off : ∀ x ∉ privateNames (pool j), b x = a x) :
    (outsideRows j.1.2 (privateNames (pool j))).evalNAE b =
      (outsideRows j.1.2 (privateNames (pool j))).evalNAE a := by
  apply CNF.evalNAE_congr
  intro x used
  obtain ⟨r,listed,s,hit⟩ := CNF.mem_vars.mp used
  exact off x ((mem_outside.mp listed).2 (x,s) hit)

private theorem split_eval (f : Formula) (ns : Names) (a : Nat → Bool) :
    f.evalNAE a = true ↔ (localRows f ns).evalNAE a = true ∧ (outsideRows f ns).evalNAE a = true := by
  simp only [models_iff]
  constructor
  · intro all
    exact ⟨fun r h => all r (mem_local.mp h).1,fun r h => all r (mem_outside.mp h).1⟩
  · rintro ⟨localGood,keptGood⟩ r listed
    by_cases removed : ∃ l ∈ r,l.1 ∈ ns
    · exact localGood r (mem_local.mpr ⟨listed,removed⟩)
    · exact keptGood r (mem_outside.mpr ⟨listed,fun l hl hh => removed ⟨l,hl,hh⟩⟩)

theorem inspect_exact {j : Job} {t : Board} (found : inspect j = some t) (a : Nat → Bool) :
    t.1.Holds a ∧ t.2.evalNAE a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ privateNames (pool j), b x = a x) ∧ j.1.1.Holds b ∧ j.1.2.evalNAE b = true := by
  obtain ⟨sorted,_,rows,chosen,rfl⟩ := inspect_data found
  have split : (j.1.1 ++ render j.2 rows).Holds a ↔ j.1.1.Holds a ∧ (render j.2 rows).Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  change (j.1.1 ++ render j.2 rows).Holds a ∧
    (outsideRows j.1.2 (privateNames (pool j))).evalNAE a = true ↔ _
  rw [split,inspect_projection sorted chosen a]
  constructor
  · rintro ⟨⟨core,b,off,localGood⟩,kept⟩
    exact ⟨b,off,(held_agrees off).mpr core,
      (split_eval ..).mpr ⟨localGood,(outside_agrees off).trans kept⟩⟩
  · rintro ⟨b,off,core,model⟩
    obtain ⟨localGood,kept⟩ := (split_eval j.1.2 (privateNames (pool j)) b).mp model
    exact ⟨⟨(held_agrees off).mp core,b,off,localGood⟩,(outside_agrees off).symm.trans kept⟩

theorem inspect_sat {j : Job} {t : Board} (found : inspect j = some t) : BoardSat t ↔ BoardSat j.1 := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,valid⟩ := (inspect_exact found a).mp model
    exact ⟨b,valid⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(inspect_exact found b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem inspect_size {j : Job} {t : Board} (found : inspect j = some t) :
    List.Sublist t.2 j.1.2 ∧ t.2.length < j.1.2.length ∧
      ∃ added : XORSAT.System, t.1 = j.1.1 ++ added ∧ added.length ≤ 16 ∧
        ∀ e ∈ added,e.vars.length ≤ 4 ∧ e.vars ⊆ pinNames j.2 := by
  obtain ⟨_,nonempty,rows,chosen,rfl⟩ := inspect_data found
  obtain ⟨s,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨v,active,rfl⟩ := Blocks.block_cases (discover_mem.mp (pool_data seen).1)
  have live := CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1
  obtain ⟨r,listed,sign,used⟩ := CNF.mem_vars.mp live
  have hit : TwoTerminal.touches (privateNames (pool j)) r = true :=
    (TwoTerminal.touches_iff ..).mpr ⟨(v,sign),used,mem_private.mpr ⟨_,seen,seed_hit active⟩⟩
  refine ⟨List.filter_sublist,?_,render j.2 rows,rfl,?_,fun _ hv => render_local hv⟩
  · exact List.length_filter_lt_length_iff_exists.mpr ⟨r,listed,by simp [hit]⟩
  · simpa [render] using decode_rows_le chosen

def step (s : Board) : Option Board :=
  (quadruples s.2).findSome? (fun p => inspect (s,p))

theorem step_cases {s t : Board} (found : step s = some t) :
    ∃ p ∈ quadruples s.2, inspect (s,p) = some t :=
  List.exists_of_findSome?_eq_some found

theorem step_sat {s t : Board} (found : step s = some t) : BoardSat t ↔ BoardSat s := by
  obtain ⟨p,_,h⟩ := step_cases found
  exact inspect_sat h

theorem step_size {s t : Board} (found : step s = some t) :
    List.Sublist t.2 s.2 ∧ t.2.length < s.2.length ∧
      ∃ added : XORSAT.System, t.1 = s.1 ++ added ∧ added.length ≤ 16 ∧
        ∀ e ∈ added, e.vars.length ≤ 4 ∧ e.vars ⊆ s.2.vars := by
  obtain ⟨p,listed,h⟩ := step_cases found
  obtain ⟨sub,less,added,out,count,every⟩ := inspect_size h
  exact ⟨sub,less,added,out,count,fun e used => ⟨(every e used).1,
    List.Subset.trans (every e used).2 (quadruples_live listed)⟩⟩

def tick (s : Board) : Board := (step s).getD s

def run (s : Board) : Nat → Board
  | 0 => s
  | k+1 => match step s with
    | none => s
    | some t => run t k

def close (f : Formula) : Board := run ([],f) f.length

theorem run_agrees (k : Nat) (s : Board) : run s k = tick^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none =>
      have fixed : tick s = s := by simp [tick,h]
      simp [run,h,Function.iterate_fixed fixed]
    | some t =>
      rw [Function.iterate_succ_apply]
      simpa only [run,tick,h,Option.getD_some] using ih t

theorem run_sat (k : Nat) (s : Board) : BoardSat (run s k) ↔ BoardSat s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa [run,h,ih] using step_sat h

theorem close_sat (f : Formula) : BoardSat (close f) ↔ f.NAESatisfiable := by
  exact (run_sat ..).trans (by simp [BoardSat,AffineSystem.Holds,CNF.NAESatisfiable])

theorem run_terminal (k : Nat) (s : Board) (enough : s.2.length ≤ k) : step (run s k) = none := by
  induction k generalizing s with
  | zero =>
    cases h : step s with
    | none => exact h
    | some t => exact (by have less := (step_size h).2.1; omega : False).elim
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa only [run,h] using ih t (by have less := (step_size h).2.1; omega)

theorem close_terminal (f : Formula) : step (close f) = none := run_terminal _ _ le_rfl

#print axioms inspect_projection
#print axioms inspect_exact
#print axioms inspect_size
#print axioms step_size
#print axioms close_sat
#print axioms close_terminal

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine
