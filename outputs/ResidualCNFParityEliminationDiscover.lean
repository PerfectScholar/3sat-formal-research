import ResidualCNFParityEliminationCheck

/-! Propose independent XOR definitions from actual clauses, then validate the proposal. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def seed (row : Clause Nat) : List Binding :=
  let x := row.headD (0,false)
  let y := row.tail.headD (0,false)
  let z := row.tail.tail.headD (0,false)
  if ((((decide (row.length = 3) && x.2) && y.2) && !z.2) && decide (x.1 < y.1)) &&
      decide (y.1 < z.1)
  then [(z.1,x.1,y.1)] else []

def discover (f : CNF Nat) : List Binding :=
  (f.flatMap seed).filter (bindingPresent f)

def autoProject (f : CNF Nat) : CNF Nat := checkedProjectThree (discover f) f

theorem autoProject_sat (f : CNF Nat) : (autoProject f).Satisfiable ↔ f.Satisfiable :=
  checkedProjectThree_sat (discover f) f

theorem seed_binding (d : Binding) (ordered : d.2.1 < d.2.2 ∧ d.2.2 < d.1) :
    (header [d]).flatMap seed = [d] := by
  rcases d with ⟨out,u,v⟩
  simp [header,PolarityProjection.xorRows,seed,ordered.1,ordered.2]

theorem seeds_header (defs : List Binding)
    (ordered : ∀ d ∈ defs, d.2.1 < d.2.2 ∧ d.2.2 < d.1) : (header defs).flatMap seed = defs := by
  induction defs with
  | nil => rfl
  | cons d ds ih =>
    have split : header (d::ds) = header [d] ++ header ds := by
      simp [header]
    rw [split,List.flatMap_append,seed_binding d (ordered d List.mem_cons_self),
      ih (fun e he => ordered e (List.mem_cons_of_mem _ he))]
    rfl

theorem bindingPresent_iff (f : CNF Nat) (d : Binding) :
    bindingPresent f d = true ↔ header [d] ⊆ f := by
  simp only [bindingPresent,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun h _ hr => h _ hr,fun h _ hr => h hr⟩

theorem discover_header (defs : List Binding)
    (ordered : ∀ d ∈ defs, d.2.1 < d.2.2 ∧ d.2.2 < d.1) :
    discover (header defs) = defs := by
  rw [discover,seeds_header defs ordered]
  apply List.filter_eq_self.mpr
  intro d used
  apply (bindingPresent_iff _ _).mpr
  intro r single
  obtain ⟨e,one,hit⟩ := List.mem_flatMap.mp single
  have same := List.mem_singleton.mp one
  subst e
  exact List.mem_flatMap.mpr ⟨d,used,hit⟩

theorem autoProject_header (defs : List Binding) (valid : Independent defs)
    (ordered : ∀ d ∈ defs, d.2.1 < d.2.2 ∧ d.2.2 < d.1) :
    autoProject (header defs) = [] := by
  have yes : validate defs (header defs) = true :=
    (validate_exact ..).mpr ⟨valid,fun _ h => h⟩
  have width : ∀ r ∈ header defs, r.length ≤ 3 := by
    intro r used
    obtain ⟨d,_,rows⟩ := List.mem_flatMap.mp used
    simp only [PolarityProjection.xorRows,List.mem_cons,List.not_mem_nil,or_false] at rows
    rcases rows with rfl | rfl | rfl | rfl <;> simp
  have stripped : strip defs (header defs) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [used]
  simp [autoProject,discover_header defs ordered,checkedProjectThree,yes,
    projectThree_eq defs (header defs) width,project,stripped]

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

set_option maxHeartbeats 650000 in
theorem seed_poly : ComputableInPolyTime seed encRow encDefinitions := by
  let row := id' (encIn := encRow)
  let tail := listTail encLit
  let literal := listHeadDWithInput row (const (0,false))
  let x := literal
  let y := literal.comp tail
  let z := literal.comp (tail.comp tail)
  have fits := decide_eq' (length_list encLit) (const 3)
  have signs := bool_and' (bool_and' (bool_and' fits x.snd') y.snd') (bool_not.comp z.snd')
  have ready := bool_and' (bool_and' signs (binary_lt' x.fst' y.fst')) (binary_lt' y.fst' z.fst')
  have output := cons' (z.fst'.prod (x.fst'.prod y.fst')) (const [])
  exact (ready.ite output (const [])).of_enc_eq (fun _ => rfl)

theorem discover_poly : ComputableInPolyTime discover encCNF encDefinitions := by
  have candidates := flatMapWith (encP := encBool) (encA := encRow) (encB := encBinding)
    (seed_poly.comp (snd encBool encRow)) (const true) id'
  exact filterWithInput (test := bindingPresent) candidates bindingPresent_poly

theorem autoProject_poly : ComputableInPolyTime autoProject encCNF encCNF :=
  checkedProjectThree_poly.comp (discover_poly.prod id')

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.autoProject_sat
#print axioms CanonicalResidual.ParityElimination.autoProject_poly
#print axioms CanonicalResidual.ParityElimination.autoProject_header
