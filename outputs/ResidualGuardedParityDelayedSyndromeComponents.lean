import ResidualGuardedParityDelayedFactoredSyndromeLocal
import ResidualComponents

/-! Separate the incidence components of local factors and shared equations. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Blocks

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual (Key Row vars touched mem_vars mem_touched)
open CanonicalResidual.Separator (component component_seed extend_inside)

def edge (ns : List Nat) : Row := (ns.map (fun v => (v,true))).toFinset

def graph (G : Equations) (fs : Body) : Key :=
  ((fs.map (fun f => edge f.1)) ++ (G.map (fun e => edge e.vars))).toFinset

def components (G : Equations) (fs : Body) : Finset (Finset Nat) :=
  CanonicalResidual.Components.blocks (graph G fs)

def meets (ns : List Nat) (S : Finset Nat) : Bool := ns.any (fun v => decide (v ∈ S))

theorem meets_exact (ns : List Nat) (S : Finset Nat) :
    meets ns S = true ↔ ∃ v ∈ ns, v ∈ S := by
  simp only [meets,List.any_eq_true,decide_eq_true_eq]

def factorsAt (fs : Body) (S : Finset Nat) : Body :=
  fs.filter (fun f => meets f.1 S)

def rowsAt (G : Equations) (S : Finset Nat) : Equations :=
  G.filter (fun e => meets e.vars S)

def zeroFactors (fs : Body) : Body := fs.filter (fun f => f.1.isEmpty)

def zeroRows (G : Equations) : Equations := G.filter (fun e => e.vars.isEmpty)

theorem graph_factor {G : Equations} {fs : Body} {f : Factor} (used : f ∈ fs) :
    edge f.1 ∈ graph G fs :=
  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem used))

theorem graph_row {G : Equations} {fs : Body} {e : Eqn} (used : e ∈ G) :
    edge e.vars ∈ graph G fs :=
  List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem used))

private theorem edge_has {ns : List Nat} {v : Nat} (used : v ∈ ns) : (v,true) ∈ edge ns :=
  List.mem_toFinset.mpr (List.mem_map_of_mem used)

theorem graph_vertex {G : Equations} {fs : Body} {ns : List Nat} {v : Nat}
    (present : edge ns ∈ graph G fs) (inside : v ∈ ns) : v ∈ vars (graph G fs) :=
  mem_vars.mpr ⟨edge ns,present,true,edge_has inside⟩

theorem edge_within {G : Equations} {fs : Body} {S : Finset Nat} {ns : List Nat}
    (block : S ∈ components G fs) (present : edge ns ∈ graph G fs)
    (active : meets ns S = true) : ∀ v ∈ ns, v ∈ S := by
  obtain ⟨w,hw,hS⟩ := (meets_exact ..).mp active
  intro v hv
  exact extend_inside (CanonicalResidual.Components.block_closed block) present
    (edge_has hw) (edge_has hv) hS (by simp)

private theorem marked_block {G : Equations} {fs : Body} {v : Nat}
    (alive : v ∈ vars (graph G fs)) : component (graph G fs) ∅ v ∈ components G fs :=
  Finset.mem_image.mpr ⟨v,alive,rfl⟩

theorem factorsAt_valid (fs : Body) (S : Finset Nat) (valid : Valid fs) : Valid (factorsAt fs S) :=
  ⟨fun f hf => valid.1 f (List.mem_filter.mp hf).1,valid.2.sublist List.filter_sublist⟩

private theorem equations_congr {e : Eqn} {a b : Assignment} (eq : ∀ v ∈ e.vars, a v = b v) :
    e.Holds a ↔ e.Holds b := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left eq]

def makeZero (G : Equations) (fs : Body) : Bool :=
  alive (zeroFactors fs) && (zeroRows G).all fun e => !e.rhs

theorem makeZero_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    makeZero G fs = true ↔ ∀ a, Holds (zeroFactors fs) a ∧ (zeroRows G).Holds a := by
  have validZ : Valid (zeroFactors fs) :=
    ⟨fun f hf => valid.1 f (List.mem_filter.mp hf).1,valid.2.sublist List.filter_sublist⟩
  have independent (a b : Assignment) : Holds (zeroFactors fs) a ↔ Holds (zeroFactors fs) b := by
    unfold Holds
    apply forall_congr'
    intro f
    apply forall_congr'
    intro hf
    have no : f.1 = [] := List.isEmpty_iff.mp (List.mem_filter.mp hf).2
    exact local_congr (validZ.1 f hf) (fun v hv => (List.not_mem_nil (no ▸ hv)).elim)
  have zeroEq (a : Assignment) :
      (zeroRows G).all (fun e => !e.rhs) = true ↔ (zeroRows G).Holds a := by
    rw [List.all_eq_true]
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    have no : e.vars = [] := List.isEmpty_iff.mp (List.mem_filter.mp he).2
    cases bit : e.rhs <;> simp [AffineEquation.Holds,no,Bool.zero_eq_false,bit]
  simp only [makeZero,Bool.and_eq_true_iff,alive_exact _ validZ]
  constructor
  · rintro ⟨⟨a,model⟩,zero⟩ b
    exact ⟨(independent a b).mp model,(zeroEq b).mp zero⟩
  · intro all
    let a : Assignment := fun _ => false
    exact ⟨⟨a,(all a).1⟩,(zeroEq a).mpr (all a).2⟩

theorem components_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (makeZero G fs = true ∧ ∀ S ∈ components G fs,
      ∃ a, Holds (factorsAt fs S) a ∧ (rowsAt G S).Holds a) ↔
    ∃ a, Holds fs a ∧ G.Holds a := by
  constructor
  · rintro ⟨zero,parts⟩
    classical
    let witness (S : Finset Nat) : Assignment :=
      if h : S ∈ components G fs then Classical.choose (parts S h) else fun _ => false
    let a : Assignment := fun v => witness (component (graph G fs) ∅ v) v
    have atScope {S : Finset Nat} (inBlocks : S ∈ components G fs) (v : Nat) (hv : v ∈ S) :
        a v = witness S v := by
      obtain ⟨seed,hSeed,rfl⟩ := Finset.mem_image.mp inBlocks
      have live := CanonicalResidual.Components.component_within hSeed hv
      have same := CanonicalResidual.Components.component_eq live hSeed
        (component_seed (graph G fs) ∅ v) hv
      simp only [a,same]
    have spec (S : Finset Nat) (hS : S ∈ components G fs) :
        Holds (factorsAt fs S) (witness S) ∧ (rowsAt G S).Holds (witness S) := by
      simpa only [witness,dite_eq_left hS] using Classical.choose_spec (parts S hS)
    refine ⟨a,?_,?_⟩
    · intro f hf
      cases scope : f.1 with
      | nil => exact ((makeZero_exact G fs valid).mp zero a).1 f (List.mem_filter.mpr ⟨hf,by simp [scope]⟩)
      | cons v vs =>
        let S := component (graph G fs) ∅ v
        have hv : v ∈ f.1 := by simp [scope]
        have hS : S ∈ components G fs := marked_block (graph_vertex (graph_factor hf) hv)
        have active : meets f.1 S = true := (meets_exact ..).mpr ⟨v,hv,component_seed ..⟩
        have covers := edge_within hS (graph_factor hf) active
        exact (local_congr (valid.1 f hf) (fun w hw => atScope hS w (covers w hw))).mpr
          ((spec S hS).1 f (List.mem_filter.mpr ⟨hf,active⟩))
    · intro e he
      cases scope : e.vars with
      | nil => exact ((makeZero_exact G fs valid).mp zero a).2 e (List.mem_filter.mpr ⟨he,by simp [scope]⟩)
      | cons v vs =>
        let S := component (graph G fs) ∅ v
        have hv : v ∈ e.vars := by simp [scope]
        have hS : S ∈ components G fs := marked_block (graph_vertex (graph_row he) hv)
        have active : meets e.vars S = true := (meets_exact ..).mpr ⟨v,hv,component_seed ..⟩
        have covers := edge_within hS (graph_row he) active
        exact (equations_congr (fun w hw => atScope hS w (covers w hw))).mpr
          ((spec S hS).2 e (List.mem_filter.mpr ⟨he,active⟩))
  · rintro ⟨a,body,guard⟩
    refine ⟨(makeZero_exact G fs valid).mpr ?_,?_⟩
    · intro x
      constructor
      · intro f hf
        obtain ⟨hf,empty⟩ := List.mem_filter.mp hf
        have no : f.1 = [] := List.isEmpty_iff.mp empty
        exact (local_congr (valid.1 f hf) (fun v hv => (List.not_mem_nil (no ▸ hv)).elim)).mp (body f hf)
      · intro e he
        obtain ⟨he,empty⟩ := List.mem_filter.mp he
        have no : e.vars = [] := List.isEmpty_iff.mp empty
        exact (equations_congr (fun v hv => (List.not_mem_nil (no ▸ hv)).elim)).mp (guard e he)
    · intro S _
      exact ⟨a,fun f hf => body f (List.mem_filter.mp hf).1,fun e he => guard e (List.mem_filter.mp he).1⟩

theorem graph_labels (G : Equations) (fs : Body) (v : Nat) :
    v ∈ vars (graph G fs) ↔ v ∈ support fs ++ XORSAT.labels G := by
  constructor
  · rintro h
    obtain ⟨r,hr,sign,lit⟩ := mem_vars.mp h
    rcases List.mem_append.mp (List.mem_toFinset.mp hr) with fromFactor | fromRow
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp fromFactor
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp lit)
      have label : w = v := congrArg Prod.fst eq
      have seen : v ∈ f.1 := label ▸ hw
      exact List.mem_append_left _ (mem_support.mpr ⟨f,hf,seen⟩)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp fromRow
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp lit)
      have label : w = v := congrArg Prod.fst eq
      have seen : v ∈ e.vars := label ▸ hw
      exact List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,seen⟩)
  · intro h
    rcases List.mem_append.mp h with fromFactor | fromRow
    · obtain ⟨f,hf,hv⟩ := mem_support.mp fromFactor
      exact graph_vertex (graph_factor hf) hv
    · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp fromRow
      exact graph_vertex (graph_row he) hv

def componentList (G : Equations) (fs : Body) : List (Finset Nat) :=
  ((support fs ++ XORSAT.labels G).dedup.map (component (graph G fs) ∅)).dedup

theorem componentList_exact (G : Equations) (fs : Body) (S : Finset Nat) :
    S ∈ componentList G fs ↔ S ∈ components G fs := by
  simp only [componentList,List.mem_dedup,List.mem_map,components,CanonicalResidual.Components.blocks,
    Finset.mem_image,graph_labels]

def solveWith (check : Equations → Body → Bool) (G : Equations) (fs : Body) : Bool :=
  makeZero G fs && (componentList G fs).all (fun S => check (rowsAt G S) (factorsAt fs S))

theorem solveWith_exact (check : Equations → Body → Bool)
    (correct : ∀ G fs, Valid fs → (check G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a))
    (G : Equations) (fs : Body) (valid : Valid fs) : solveWith check G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  simp only [solveWith,Bool.and_eq_true_iff,List.all_eq_true,componentList_exact]
  have each (S : Finset Nat) := correct (rowsAt G S) (factorsAt fs S) (factorsAt_valid fs S valid)
  simp only [each]
  exact components_exact G fs valid

def solve (G : Equations) (fs : Body) : Bool := solveWith acceptsLocalRows G fs

theorem solve_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    solve G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  exact solveWith_exact _ acceptsLocalRows_exact G fs valid

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Blocks

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Blocks.components_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Blocks.solve_exact
