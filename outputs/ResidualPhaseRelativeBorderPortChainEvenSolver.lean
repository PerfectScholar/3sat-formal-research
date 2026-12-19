import ResidualPhaseRelativeBorderPortChainEdge
import ResidualPhaseRelativeBorderPortChainTablesNative
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Endpoint

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open NeutralCycle (Gate)
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableRows)
open Cslib.Complexity.CSP.EdgeSolver (checkModel decideSAT)

def commonParity (net : Network) : Prop :=
  ∀ gs∈net, ∀ x∈Allowed (table gs), ∀ y∈Allowed (table gs),
    parityOn Finset.univ x=parityOn Finset.univ y

def narrow (net : Network) : Bool := net.all fun gs => decide ((scope gs).length≤3)

def hasEmpty (f : CSP Table Nat) : Bool := f.any (fun c => c.rel.rows.isEmpty)

def solveTables (f : CSP Table Nat) : Option Bool :=
  if hasEmpty f then some false
  else if checkModel (double f) then some (decideSAT (double f)) else none

def solve (net : Network) : Option Bool :=
  if narrow net then solveTables (tables net) else none

theorem narrow_iff (net : Network) : narrow net=true ↔ ∀gs∈net, (scope gs).length≤3 := by
  simp [narrow]

private theorem empty_unsat {f : CSP Table Nat} (empty : hasEmpty f=true) :
    ¬ f.Satisfiable Table.sem := by
  obtain ⟨c,hc,noRows⟩ := List.any_eq_true.mp empty
  rintro ⟨a,model⟩
  have h := (Table.sem_eq_true.mp (List.all_eq_true.mp model c hc)).2
  have nil : c.rel.rows=[] := by simpa using noRows
  simp [nil] at h

theorem solveTables_sound {f : CSP Table Nat} {b : Bool} (answer : solveTables f=some b) :
    b=true ↔ f.Satisfiable Table.sem := by
  unfold solveTables at answer
  split at answer
  · rename_i empty
    obtain rfl := Option.some.inj answer
    simp [empty_unsat empty]
  · split at answer
    swap
    · simp at answer
    rename_i checked
    obtain rfl := Option.some.inj answer
    have both := (Cslib.Complexity.CSP.EdgeSolver.checkModel_eq_true _).mp checked
    exact (Cslib.Complexity.CSP.EdgeSolver.decideSAT_eq_true_full _).trans
      ((and_iff_right both.1).trans ((and_iff_right both.2).trans (double_exact _)))

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) :
    b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    exact (solveTables_sound answer).trans (tables_exact ((narrow_iff net).mp thin))
  · simp at answer

private theorem table_present {gs : List Gate} (width : (scope gs).length≤3)
    (notEmpty : (table gs).rel.rows.isEmpty=false) : (Allowed (table gs)).Nonempty := by
  have widths : ∀ r∈(table gs).rel.rows, r.length=(scope gs).length :=
    fun r hr => (choices_exact width r).mp (List.mem_filter.mp hr).1
  have wellFormed : (table gs).rel.wellFormed=true := Table.wellFormed_eq_true.mpr widths
  have present : ∃ r, r∈(table gs).rel.rows := by
    cases seq : (table gs).rel.rows with
    | nil => simp [seq] at notEmpty
    | cons r tail => exact ⟨r,List.mem_cons_self⟩
  obtain ⟨r,hr⟩ := present
  have yes := Table.sem_eq_true.mpr ⟨wellFormed,hr⟩
  change ∃ x : Fin (scope gs).length → Bool, (table gs).rel.sem (List.ofFn x)=true
  rw [← widths r hr]
  refine ⟨r.get,?_⟩
  simpa using yes

theorem solve_complete {net : Network} (valid : Valid net) (parity : commonParity net) :
    ∃ b, solve net=some b := by
  have width : ∀gs∈net, (scope gs).length≤3 := by
    intro gs hg
    exact (scope_length gs).le.trans (valid.1 gs hg).2.1
  have thin := (narrow_iff net).mpr width
  unfold solve
  rw [ite_eq_left thin]
  unfold solveTables
  by_cases empty : hasEmpty (tables net)=true
  · simp [empty]
  · rw [ite_eq_right empty]
    have edge := double_edge (tables net) (tables_scope_nodup net) (fun v => by
      rw [tables_count]; exact valid.2 v)
    have even := double_even (tables net) (fun c hc => by
      obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hc
      refine parity_exchange_small (by
        change Fintype.card (Fin (scope gs).length)≤3
        simpa only [Fintype.card_fin] using width gs used)
        (table_present (width gs used) ?_) (parity gs used)
      cases ep : (table gs).rel.rows.isEmpty
      · rfl
      · exfalso
        exact empty (List.any_eq_true.mpr ⟨table gs,List.mem_map_of_mem used,ep⟩))
    simp [(Cslib.Complexity.CSP.EdgeSolver.checkModel_eq_true _).mpr ⟨edge,even⟩]

private abbrev V := encNat
private abbrev E := encodeTables
private abbrev C := encConstraint encTable V

set_option maxHeartbeats 1150000

private theorem firstName_poly : ComputableInPolyTime firstName V V :=
  binary_mul' (const 2) id'

private theorem secondName_poly :
    ComputableInPolyTime (fun p : CSP Table Nat × Nat => secondName p.1 p.2)
      (encPair E V) V := by
  let out := snd E V
  have occurs := countWithInput ((Cslib.Complexity.CSP.computableInPolyTime_vars encTable V).comp
    (fst E V)) out
  have tag := (decide_eq' occurs (const 1)).ite (const (encOut := V) 0) (const 1)
  have label := binary_add' (firstName_poly.comp out) tag
  exact label.of_enc_eq (fun p => by
    change encNat (secondName p.1 p.2) =
      encNat (firstName p.2+(if decide (p.1.vars.count p.2=1)=true then 0 else 1))
    simp [secondName,firstName])

theorem double_poly : ComputableInPolyTime double E E := by
  have left := map (encConstraint_mk_polyTime (encConstraint_rel_polyTime (id' (encIn := C)))
    ((map firstName_poly).comp (encConstraint_scope_polyTime (id' (encIn := C)))))
  let constraint := snd E C
  have renamed := mapWithInput (f := fun (p : CSP Table Nat × Constraint Table Nat) v => secondName p.1 v)
    (encConstraint_scope_polyTime constraint)
    (secondName_poly.comp ((fst (encPair E C) V).fst'.prod (snd (encPair E C) V)))
  have right := mapWithInput (f := fun (f : CSP Table Nat) c => c.relabel (secondName f)) id'
    (encConstraint_mk_polyTime (encConstraint_rel_polyTime constraint) renamed)
  exact (listAppend' left right).of_enc_eq fun _ => rfl

theorem narrow_poly : ComputableInPolyTime narrow encodeNet encBool := by
  let S := encodeRegion
  let Q := encodeNet
  have short := (unary_le' ((length_list V).comp scope_poly) (const 3))
  exact allWithInput (test := fun (_ : Network) gs => decide ((scope gs).length≤3))
    (id' (encIn := Q)) (short.comp (snd Q S))

theorem solveTables_poly : ComputableInPolyTime solveTables E (encOption encBool) := by
  have nil := (listIsEmpty' (encList encBool)).comp
    (computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (id' (encIn := C))))
  have contradictory := anyWithInput (test := fun (_ : CSP Table Nat) c => c.rel.rows.isEmpty)
    (id' (encIn := E)) (nil.comp (snd E C))
  have checked := Cslib.Complexity.CSP.EdgeSolver.computableInPolyTime_checkModel.comp double_poly
  have result := (optionSome encBool).comp
    (Cslib.Complexity.CSP.EdgeSolver.computableInPolyTime_decideSAT.comp double_poly)
  exact contradictory.ite (const (some false)) (checked.ite result (const none))

theorem solve_poly : ComputableInPolyTime solve encodeNet (encOption encBool) :=
  narrow_poly.ite (solveTables_poly.comp tables_poly) (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge
