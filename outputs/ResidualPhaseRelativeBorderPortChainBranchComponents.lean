import ResidualPhaseRelativeBorderPortChainExchangeBranchSearch
import ResidualPhaseComponentDiscover

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components

open Cslib.Logic.PL Cslib.Logic.PL.CSP

abbrev Names := List Nat

def zones (f : Tables) : List Names := Component.zones f.varCNF

def seed (c : Constraint Table Nat) : Nat := c.scope.headD 0

def part (f : Tables) (names : Names) : Tables :=
  f.filter fun c => names.contains (seed c)

def parts (f : Tables) : List Tables := (zones f).map (part f)

theorem part_mem (f : Tables) (names : Names) (c : Constraint Table Nat) :
    c∈part f names ↔ c∈f ∧ seed c∈names := by simp [part]

theorem seed_mem (c : Constraint Table Nat) (nonempty : c.scope≠[]) : seed c∈c.scope := by
  cases eq : c.scope with
  | nil => exact (nonempty eq).elim
  | cons v tail => simp [seed,eq]

private theorem var_of_scope {f : Tables} {c : Constraint Table Nat} (used : c∈f)
    {v : Nat} (present : v∈c.scope) : v∈f.varCNF.distinctVars := by
  apply CNF.mem_distinctVars.mpr
  rw [CSP.vars_varCNF]
  exact List.mem_flatMap.mpr ⟨c,used,present⟩

private theorem scope_of_var {f : Tables} {v : Nat} (present : v∈f.varCNF.distinctVars) :
    ∃ c∈f, v∈c.scope := by
  have used := CNF.mem_distinctVars.mp present
  rw [CSP.vars_varCNF] at used
  exact List.mem_flatMap.mp used

private theorem zone_cases {f : Tables} {s : Names} (seen : s∈zones f) :
    ∃ v∈f.varCNF.distinctVars, Component.zone f.varCNF (Component.links f.varCNF) v=s :=
  List.mem_map.mp (List.mem_dedup.mp seen)

theorem zone_closed {f : Tables} {s : Names} (seen : s∈zones f)
    {c : Constraint Table Nat} (used : c∈f) {u v : Nat}
    (a : u∈c.scope) (b : v∈c.scope) (inside : u∈s) : v∈s := by
  obtain ⟨root,_,rfl⟩ := zone_cases seen
  have row : c.scope.map (fun w => (w,true))∈f.varCNF := List.mem_map_of_mem used
  have atU : (u,true)∈c.scope.map (fun w => (w,true)) := List.mem_map_of_mem a
  have atV : (v,true)∈c.scope.map (fun w => (w,true)) := List.mem_map_of_mem b
  exact Component.zone_holds_row row atU atV inside

theorem zone_no_overlap {f : Tables} {s t : Names} (hs : s∈zones f) (ht : t∈zones f)
    {v : Nat} (left : v∈s) (right : v∈t) : s=t := by
  obtain ⟨u,_,rfl⟩ := zone_cases hs
  obtain ⟨w,_,rfl⟩ := zone_cases ht
  exact Component.zone_eq_on_overlap left right

theorem part_shape (f : Tables) (shape : Shape f) (names : Names) : Shape (part f names) := by
  have keep (c : Constraint Table Nat) (used : c∈part f names) : c∈f :=
    ((part_mem f names c).mp used).1
  refine ⟨fun c hc => shape.formed c (keep c hc),fun c hc => shape.arity c (keep c hc),
    fun c hc => shape.widths c (keep c hc),fun c hc => shape.distinct c (keep c hc),?_,
    fun c hc => shape.parity c (keep c hc),fun c hc => shape.scopes c (keep c hc)⟩
  intro v
  have occurrences : List.Sublist (part f names).vars f.vars :=
    List.filter_sublist.flatMap Constraint.scope
  exact (occurrences.count_le v).trans (shape.uses v)

theorem part_nonempty {f : Tables} (openScopes : ∀ c∈f, c.scope≠[])
    {s : Names} (seen : s∈zones f) : part f s≠[] := by
  obtain ⟨root,live,same⟩ := zone_cases seen
  obtain ⟨c,hc,inside⟩ := scope_of_var live
  have own : root∈s := same ▸ Component.zone_seed live
  have inPart := (part_mem f s c).mpr ⟨hc,zone_closed seen hc inside (seed_mem c (openScopes c hc)) own⟩
  exact List.ne_nil_of_mem inPart

theorem parts_sat {f : Tables} (openScopes : ∀ c∈f, c.scope≠[]) :
    f.Satisfiable Table.sem ↔ ∀ g∈parts f, g.Satisfiable Table.sem := by
  constructor
  · rintro ⟨a,model⟩ _ used
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
    exact ⟨a,List.all_eq_true.mpr fun c hc => List.all_eq_true.mp model c ((part_mem _ _ _).mp hc).1⟩
  · intro all
    classical
    have localSat (s : Names) (hs : s∈zones f) : (part f s).Satisfiable Table.sem :=
      all _ (List.mem_map_of_mem hs)
    let use (s : Names) : Nat → Bool :=
      if hs : s∈zones f then Classical.choose (localSat s hs) else fun _ => false
    let group := Component.zone f.varCNF (Component.links f.varCNF)
    let a := fun v => use (group v) v
    refine ⟨a,List.all_eq_true.mpr ?_⟩
    intro c hc
    let root := seed c
    have rootIn : root∈c.scope := seed_mem _ (openScopes c hc)
    have rootLive := var_of_scope hc rootIn
    have own : group root∈zones f := Component.zone_in_zones rootLive
    have rootSeen : root∈group root := Component.zone_seed rootLive
    have on : c∈part f (group root) := (part_mem _ _ _).mpr ⟨hc,rootSeen⟩
    have chosen : (part f (group root)).eval Table.sem (use (group root))=true := by
      simpa only [use,dite_eq_left own] using Classical.choose_spec (localSat (group root) own)
    have agrees : ∀ v∈c.scope, a v=use (group root) v := by
      intro v hv
      have listed : group v∈zones f := Component.zone_in_zones (var_of_scope hc hv)
      have inV : v∈group v := Component.zone_seed (var_of_scope hc hv)
      have here := zone_closed own hc rootIn hv rootSeen
      simp only [a,zone_no_overlap listed own inV here]
    exact (Constraint.eval_congr agrees).trans (List.all_eq_true.mp chosen c on)

private theorem filtered_length_sum {A B : Type} (keys : List A) (p : A → B → Bool)
    (rows : List B) (once : ∀ r∈rows, (keys.filter (fun k => p k r)).length=1) :
    (keys.map (fun k => (rows.filter (p k)).length)).sum=rows.length := by
  have insert (r : B) (rest : List B) :
      (keys.map (fun k => ((r::rest).filter (p k)).length)).sum =
        (keys.filter (fun k => p k r)).length+(keys.map (fun k => (rest.filter (p k)).length)).sum := by
    clear once rows
    induction keys with
    | nil => rfl
    | cons a tail ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      cases ha : p a r <;> simp [ha] <;> omega
  induction rows with
  | nil => simp
  | cons r rest ih =>
    rw [insert,once r List.mem_cons_self,ih (fun c hc => once c (List.mem_cons_of_mem _ hc))]
    simp only [List.length_cons]
    omega

theorem parts_size {f : Tables} (openScopes : ∀ c∈f, c.scope≠[]) :
    ((parts f).map List.length).sum=f.length := by
  simp only [parts,List.map_map,Function.comp_def,part]
  apply filtered_length_sum (zones f) (fun s c => s.contains (seed c)) f
  intro c hc
  let v := seed c
  have live := var_of_scope hc (seed_mem c (openScopes c hc))
  let owner := Component.zone f.varCNF (Component.links f.varCNF) v
  have listed : owner∈zones f := Component.zone_in_zones live
  have anchor : v∈owner := Component.zone_seed live
  let hits := (zones f).filter (fun s => s.contains v)
  have unique : hits.Nodup := (List.nodup_dedup _).filter _
  have only : hits.toFinset={owner} := by
    ext w
    simp only [List.mem_toFinset,Finset.mem_singleton,hits,List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h => zone_no_overlap h.1 listed h.2 anchor,fun eq => eq.symm ▸ ⟨listed,anchor⟩⟩
  change hits.length=1
  rw [← List.toFinset_card_of_nodup unique,only,Finset.card_singleton]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components
