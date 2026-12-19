import ResidualCyclicWindowSchedulePadding

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.SchedulePadding

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open BalancedSplit (phase children locate locate_spec)
open PhaseJoin.Cofactor
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence.Components (catalogue_ready discover_mem atSeed seed_hit seed_catalogued)
open ClosedComponentSqueeze (components allNames components_count components_closed)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (pieces)

def Contact (g : Formula) (x y : Nat) : Prop :=
  ∃ c ∈ g, ∃ a b : Bool, (x,a) ∈ c ∧ (y,b) ∈ c

def NearContacts (n p : Nat) (g : Formula) : Prop :=
  ∀ {x y}, x < y → y ≤ x+2 → y<n → x≠p → y≠p → Contact g x y

private theorem row_contact {g : Formula} {x y : Nat} (used : row x y ∈ g) : Contact g x y :=
  ⟨_,used,true,true,by simp [row],by simp [row]⟩

private theorem seed_component {g : Formula} {u : Nat} (hu : u ∈ g.vars) :
    ∃ bs ∈ components g, u ∈ bs := by
  let q := allNames g
  have original := CNF.mem_distinctVars.mpr hu
  have live : u ∈ Blocks.active q := List.mem_filter.mpr ⟨original,List.contains_iff_mem.mpr original⟩
  exact ⟨atSeed q u,discover_mem.mpr (seed_catalogued live),seed_hit live⟩

private theorem component_scope {g : Formula} {bs : List Nat} (hb : bs ∈ components g)
    {z : Nat} (inside : z ∈ bs) : z ∈ (localRows g bs).vars := by
  let q := allNames g
  have catalog : bs ∈ TwoTerminal.SignedIncidence.Components.catalogue q := discover_mem.mp hb
  have original : z ∈ g.distinctVars := (List.mem_filter.mp (Blocks.block_scope catalog inside)).1
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp original)
  exact CNF.mem_vars.mpr ⟨r,mem_local.mpr ⟨hr,(z,b),hl,inside⟩,b,hl⟩

theorem cover_except_of_contacts {n p : Nat} {g : Formula} (enough : 4 ≤ n)
    (edges : NearContacts n p g) :
    ∃ bs ∈ components g, ∀ z < n, z ≠ p → z ∈ bs := by
  let start := if p = 0 then 1 else 0
  have name {x y : Nat} (contact : Contact g x y) : x ∈ g.vars := by
    obtain ⟨c,hc,a,_,hx,_⟩ := contact
    exact CNF.mem_vars.mpr ⟨c,hc,a,hx⟩
  have root : start ∈ g.vars := by
    by_cases zero : p = 0
    · subst p
      exact name (edges (x := 1) (y := 2) (by omega) (by omega) (by omega) (by omega) (by omega))
    · by_cases one : p = 1
      · subst p
        exact name (edges (x := 0) (y := 2) (by omega) (by omega) (by omega) (by omega) (by omega))
      · simpa [start,zero] using
          (name (edges (x := 0) (y := 1) (by omega) (by omega) (by omega) (by omega) (by omega)))
  obtain ⟨bs,hb,rootHere⟩ := seed_component root
  refine ⟨bs,hb,?_⟩
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro hz apart
    by_cases atRoot : z = start
    · exact atRoot.symm ▸ rootHere
    · let prev := if z-1 = p then z-2 else z-1
      have geometry : prev < z ∧ z ≤ prev+2 ∧ prev≠p := by
        by_cases zero : p=0 <;> by_cases hop : z-1=p <;>
          simp only [start,zero,ite_true,ite_false] at atRoot <;>
          simp only [prev,hop,ite_true,ite_false] <;> omega
      have before := ih prev geometry.1 (geometry.1.trans hz) geometry.2.2
      obtain ⟨c,used,a,b,hx,hy⟩ := edges geometry.1 geometry.2.1 hz geometry.2.2 apart
      exact components_closed hb (mem_local.mpr ⟨used,(prev,a),hx,before⟩) (l := (z,b)) hy

theorem cover_except {n p : Nat} {g : Formula} (enough : 4 ≤ n)
    (edges : ∀ {x y}, x < y → y ≤ x+2 → y<n → x≠p → y≠p → row x y ∈ g) :
    ∃ bs ∈ components g, ∀ z < n, z ≠ p → z ∈ bs :=
  cover_except_of_contacts enough (fun lt near last hx hy => row_contact (edges lt near last hx hy))

private theorem no_empty_of_sat {g : Formula} (sat : g.Satisfiable) : Probe.emptyRow g = false := by
  obtain ⟨a,ha⟩ := sat
  apply Bool.eq_false_of_not_eq_true
  intro h
  have bad := (CNF.eval_eq_true_iff ..).mp ha [] ((Probe.emptyRow_iff g).mp h)
  cases bad

theorem single_phase_of_component {f : Formula} {bs : List Nat} (hb : bs ∈ components f)
    (whole : ∀ z ∈ f.vars, z ∈ bs) (sat : f.Satisfiable) : phase f = some [f] := by
  have nonempty := no_empty_of_sat sat
  have cover : localRows f bs = f := by
    apply List.filter_eq_self.mpr
    intro c hc
    have nz : c ≠ [] := by
      rintro rfl
      have impossible := (Probe.emptyRow_iff f).mpr hc
      simp [nonempty] at impossible
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil c nz
    have active := whole l.1 (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)
    exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr active⟩
  have unique {cs : List Nat} (used : cs ∈ components f) : cs = bs := by
    let q := allNames f
    have known : cs ∈ TwoTerminal.SignedIncidence.Components.catalogue q := discover_mem.mp used
    obtain ⟨v,active,eq⟩ := Blocks.block_cases known
    have own : v ∈ cs := eq ▸ seed_hit active
    have inFormula := CNF.mem_distinctVars.mp (List.mem_filter.mp active).1
    exact Blocks.overlap_equal (catalogue_ready q) known (discover_mem.mp hb) own (whole v inFormula)
  have singly : components f = [bs] := by
    cases h : components f with
    | nil => simp [h] at hb
    | cons head tail =>
      have first := unique (h.symm ▸ List.mem_cons_self)
      subst head
      have nd := (components_count f).1
      rw [h,List.nodup_cons] at nd
      have noTail : tail = [] := List.eq_nil_iff_forall_not_mem.mpr (fun z hz =>
        nd.1 ((unique (h.symm ▸ List.mem_cons_of_mem _ hz)) ▸ hz))
      simp [noTail]
  simp only [phase,nonempty,Bool.false_eq_true,ite_false,pieces,singly,List.map_cons,List.map_nil,cover]

theorem single_phase_of_contacts {n : Nat} {f : Formula} (enough : 4 ≤ n)
    (names : ∀ z ∈ f.vars, z < n) (edges : NearContacts n n f) (sat : f.Satisfiable) :
    phase f = some [f] := by
  obtain ⟨bs,hb,all⟩ := cover_except_of_contacts enough edges
  exact single_phase_of_component hb (fun z hz => all z (names z hz) (Nat.ne_of_lt (names z hz))) sat

theorem single_phase_of_star {f : Formula} {center : Nat} (live : center ∈ f.vars)
    (spokes : ∀ z ∈ f.vars, z ≠ center → Contact f center z) (sat : f.Satisfiable) :
    phase f = some [f] := by
  obtain ⟨bs,hb,seen⟩ := seed_component live
  apply single_phase_of_component hb _ sat
  intro z hz
  by_cases eq : z = center
  · exact eq.symm ▸ seen
  · obtain ⟨r,hr,a,b,ha,hb'⟩ := spokes z hz eq
    exact components_closed hb (mem_local.mpr ⟨hr,(center,a),ha,seen⟩) (l := (z,b)) hb'

theorem twice_phase {n : Nat} (enough : 4 ≤ n) : phase (twice n) = some [twice n] :=
  single_phase_of_contacts enough (fun z hz => (twice_vars (by omega) z).mp hz)
    (fun lt near last _ _ => row_contact (List.mem_append_left _ (row_mem_sweep lt near last)))
    ⟨fun _ => false,twice_true n _⟩

private theorem retained_edge {n p x y : Nat} (lt : x<y) (gap : y≤x+2) (last : y<n)
    (awayX : x≠p) (awayY : y≠p) :
    row x y ∈ (twice n).restrict p false := by
  have hx : p ≠ x := Ne.symm awayX
  have hy : p ≠ y := Ne.symm awayY
  apply CNF.mem_restrict.mpr
  refine ⟨row x y,List.mem_append_left _ (row_mem_sweep lt gap last),?_,?_⟩
  · simp [row,hx,hy]
  · simp [row,awayX,awayY]

theorem no_balanced_of_contacts {n : Nat} {f : Formula} (enough : 4 ≤ n)
    (names : ∀ z ∈ f.vars, z < n) (count : f.numVars = n)
    (phases : ∀ p ∈ f.vars, ∃ b : Bool,
      (f.restrict p b).Satisfiable ∧ NearContacts n p (f.restrict p b)) : locate f = none := by
  cases h : locate f with
  | none => rfl
  | some plan =>
    obtain ⟨⟨p,hp,rfl⟩,small⟩ := locate_spec h
    have here := CNF.mem_distinctVars.mp hp
    have pl := names p here
    obtain ⟨b,sat,contacts⟩ := phases p here
    let g := f.restrict p b
    obtain ⟨bs,hb,all⟩ := cover_except_of_contacts enough contacts
    have part : localRows g bs ∈ (phase g).getD [] := by
      have notEmpty : Probe.emptyRow g = false := no_empty_of_sat sat
      simp only [phase,notEmpty,Bool.false_eq_true,ite_false,Option.getD_some]
      exact List.mem_map_of_mem (List.mem_map_of_mem hb)
    have inPlan : localRows g bs ∈ children (BalancedSplit.atPivot f p) := by
      cases b
      · exact List.mem_append_left _ part
      · exact List.mem_append_right _ part
    have child := small (localRows g bs) inPlan
    have subset : (Finset.range n).erase p ⊆ (localRows g bs).vars.toFinset := by
      intro z hz
      obtain ⟨away,positive⟩ := Finset.mem_erase.mp hz
      exact List.mem_toFinset.mpr (component_scope hb (all z (Finset.mem_range.mp positive) away))
    have large := Finset.card_le_card subset
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr pl),Finset.card_range] at large
    change n-1 ≤ (localRows g bs).numVars at large
    rw [count] at child
    omega

theorem no_balanced_pivot {n : Nat} (enough : 4 ≤ n) : locate (twice n) = none := by
  apply no_balanced_of_contacts enough (fun z hz => (twice_vars (by omega) z).mp hz) (twice_numVars (by omega))
  intro p _
  exact ⟨false,(CNF.satisfiable_restrict_iff (twice n) p false).mpr ⟨fun _ => false,rfl,twice_true n _⟩,
    fun lt near last hx hy => row_contact (retained_edge lt near last hx hy)⟩

#print axioms cover_except_of_contacts
#print axioms single_phase_of_contacts
#print axioms single_phase_of_star
#print axioms no_balanced_of_contacts
#print axioms cover_except
#print axioms twice_phase
#print axioms no_balanced_pivot

end CanonicalResidual.SettledCutBarriers.CyclicWindow.SchedulePadding
