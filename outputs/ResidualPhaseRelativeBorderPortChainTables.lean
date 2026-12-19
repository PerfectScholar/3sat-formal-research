import ResidualPhaseRelativeBorderPortChainSparseNative
import CslibFrontier.Logics.Propositional.CSP.Table

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open NeutralCycle (Gate)

def portNames (gs : List Gate) : List Nat :=
  (gs.filter fun g => decide (2≤g.2.2)).map (fun g => g.2.2-2)

def nameFormula (names : List Nat) : CNF Nat := names.map (fun v => [(v,true)])

theorem nameFormula_vars (names : List Nat) : (nameFormula names).vars=names := by
  induction names with
  | nil => rfl
  | cons v tail ih =>
    rw [show nameFormula (v::tail)=[[(v,true)]]++nameFormula tail from rfl,CNF.vars_append,ih]
    rfl

def scope (gs : List Gate) : List Nat := (nameFormula (portNames gs)).distinctVars

theorem scope_mem (gs : List Gate) (v : Nat) : v∈scope gs ↔ v∈freePorts gs := by
  rw [scope,CNF.mem_distinctVars,nameFormula_vars]
  exact List.mem_toFinset.symm

theorem scope_nodup (gs : List Gate) : (scope gs).Nodup := CNF.nodup_distinctVars _

theorem scope_length (gs : List Gate) : (scope gs).length=(freePorts gs).card := by
  have same : (scope gs).toFinset=freePorts gs := by
    ext v
    exact List.mem_toFinset.trans (scope_mem gs v)
  rw [← same,List.toFinset_card_of_nodup (scope_nodup gs)]

theorem region_congr {gs : List Gate} {a b : Nat → Bool}
    (same : ∀ v∈scope gs, a v=b v) : region a gs ↔ region b gs := by
  have port (g : Gate) (hg : g∈gs) : read a g.2.2=read b g.2.2 := by
    generalize eq : g.2.2=k
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ v =>
        apply same v ((scope_mem gs v).mpr ?_)
        apply List.mem_toFinset.mpr
        refine List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,?_⟩,?_⟩
        · simp [eq]
        · omega
  exact exists_congr fun model =>
    forall₂_congr fun g hg => by simp only [holds,port g hg]

def bitWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitWords n).map (false::·) ++ (bitWords n).map (true::·)

theorem mem_bitWords (n : Nat) (r : List Bool) : r∈bitWords n ↔ r.length=n := by
  induction n generalizing r with
  | zero => simp [bitWords]
  | succ n ih =>
    cases r with
    | nil => simp [bitWords]
    | cons v vs =>
      cases v <;> simp [bitWords,ih]

def choices (n : Nat) : List (List Bool) :=
  if n=0 then bitWords 0 else if n=1 then bitWords 1 else if n=2 then bitWords 2 else bitWords 3

theorem choices_count (n : Nat) : (choices n).length≤8 := by
  unfold choices
  split_ifs <;> decide

theorem choices_exact {n : Nat} (h : n≤3) (r : List Bool) : r∈choices n ↔ r.length=n := by
  interval_cases n <;> simp [choices,mem_bitWords]

def withBits (gs : List Gate) (bits : List Bool) : Nat → Bool :=
  SAT.assignment (nameFormula (scope gs)) bits

def testRow (gs : List Gate) (bits : List Bool) : Bool := TwoSAT.solve (cofactor (withBits gs bits) gs)

def table (gs : List Gate) : Constraint Table Nat :=
  ⟨⟨(scope gs).length, (choices (scope gs).length).filter (testRow gs)⟩,scope gs⟩

theorem table_rows_count (gs : List Gate) : (table gs).rel.rows.length≤8 :=
  (List.length_filter_le _ _).trans (choices_count _)

theorem table_exact {gs : List Gate} (width : (scope gs).length≤3) (a : Nat → Bool) :
    (table gs).eval Table.sem a=true ↔ region a gs := by
  have aligned : ∀ v∈scope gs, withBits gs ((scope gs).map a) v=a v := by
    intro v hv
    unfold withBits
    have live : v∈(nameFormula (scope gs)).vars := by simpa only [nameFormula_vars] using hv
    simpa only [nameFormula_vars] using SAT.assignment_vars_map _ a live
  have formed : (table gs).rel.wellFormed=true := by
    apply Table.wellFormed_eq_true.mpr
    intro row hr
    exact (choices_exact width row).mp (List.mem_filter.mp hr).1
  have enumerate : (scope gs).map a∈choices (scope gs).length :=
    (choices_exact width _).mpr (List.length_map _)
  change (table gs).rel.sem ((scope gs).map a)=true ↔ region a gs
  rw [Table.sem_eq_true,and_iff_right formed]
  change (scope gs).map a∈(choices (scope gs).length).filter (testRow gs) ↔ _
  rw [List.mem_filter,and_iff_right enumerate,testRow,cofactor_exact]
  exact region_congr aligned

def tables (net : Network) : CSP Table Nat := net.map table

theorem tables_exact {net : Network} (width : ∀ gs∈net, (scope gs).length≤3) :
    (tables net).Satisfiable Table.sem ↔ Feasible net := by
  unfold CSP.Satisfiable Feasible
  apply exists_congr
  intro a
  simp only [CSP.eval,List.all_eq_true,tables,List.forall_mem_map]
  exact forall₂_congr fun gs hg => table_exact (width gs hg) a

theorem tables_scope_nodup (net : Network) : ∀ c∈tables net, c.scope.Nodup := by
  intro c hc
  obtain ⟨gs,_,rfl⟩ := List.mem_map.mp hc
  exact scope_nodup gs

theorem tables_count (net : Network) (v : Nat) :
    (tables net).vars.count v=exteriorUse net v := by
  induction net with
  | nil => rfl
  | cons gs tail ih =>
    change (((scope gs)++(tables tail).vars).count v) =
      ((gs::tail).filter fun hs => decide (v∈freePorts hs)).length
    rw [List.count_append,ih,List.filter_cons]
    by_cases used : v∈freePorts gs
    · have once := List.count_eq_one_of_mem (scope_nodup gs) ((scope_mem gs v).mpr used)
      simp [used,once,Nat.add_comm,exteriorUse]
    · have none := List.count_eq_zero.mpr (fun h => used ((scope_mem gs v).mp h))
      simp [used,none,exteriorUse]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge
