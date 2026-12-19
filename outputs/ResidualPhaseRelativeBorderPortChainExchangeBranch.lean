import ResidualPhaseRelativeBorderPortChainParityLiftNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString Cslib.Complexity
open Cslib.Complexity.CSP.EdgeSolver (checkConstraint checkConstraint_sound checkModel_eq_true decideSAT)

abbrev Tables := CSP Table Nat
abbrev Pins := List (Nat × Bool)

def permits (pins : Pins) (v : Nat) (b : Bool) : Bool :=
  pins.all fun p => (p.1 != v) || (p.2 == b)

theorem permits_iff (pins : Pins) (v : Nat) (b : Bool) :
    permits pins v b=true ↔ ∀ p∈pins, p.1=v → b=p.2 := by
  simp only [permits,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro h p hp eq
    exact ((h p hp).resolve_left (not_not_intro eq)).symm
  · intro h p hp
    by_cases eq : p.1=v
    · exact Or.inr (h p hp eq).symm
    · exact Or.inl eq

def rowFits (pins : Pins) (names : List Nat) (w : List Bool) : Bool :=
  names.zipIdx.all fun p => permits pins p.1 (w.getD p.2 false)

theorem rowFits_ofFn (pins : Pins) (names : List Nat) (x : Fin names.length → Bool) :
    rowFits pins names (List.ofFn x)=true ↔ ∀ i : Fin names.length, permits pins names[i.val] (x i)=true := by
  have bit (i : Fin names.length) : (List.ofFn x).getD i.val false=x i := by
    rw [List.getD_eq_getElem (List.ofFn x) false (by simpa only [List.length_ofFn] using i.isLt),
      List.getElem_ofFn]
  simp only [rowFits,List.all_eq_true,Prod.forall,List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · intro h i
    have hit := h names[i.val] i.val (by simp [i.isLt])
    rwa [bit i] at hit
  · intro h v i listed
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp listed
    rw [bit ⟨i,hi⟩]
    exact h ⟨i,hi⟩

abbrev restrict (pins : Pins) (c : Constraint Table Nat) : Constraint Table Nat :=
  ⟨⟨c.rel.arity,c.rel.rows.filter (rowFits pins c.scope)⟩,c.scope⟩

def condition (pins : Pins) (f : Tables) : Tables := f.map (restrict pins)

theorem restrict_formed (pins : Pins) (c : Constraint Table Nat) (h : c.rel.wellFormed=true) :
    (restrict pins c).rel.wellFormed=true :=
  Table.wellFormed_eq_true.mpr fun r hr => Table.wellFormed_eq_true.mp h r (List.mem_filter.mp hr).1

theorem restrict_sem (pins : Pins) (c : Constraint Table Nat) (formed : c.rel.wellFormed=true)
    (w : List Bool) :
    (restrict pins c).rel.sem w=true ↔ c.rel.sem w=true ∧ rowFits pins c.scope w=true := by
  simp only [Table.sem_eq_true,restrict_formed pins c formed,formed,true_and]
  exact List.mem_filter

theorem restrict_allowed (pins : Pins) (c : Constraint Table Nat) (formed : c.rel.wellFormed=true)
    (x : Fin c.scope.length → Bool) :
    x∈Allowed (restrict pins c) ↔ x∈Allowed c ∧
      ∀ i : Fin c.scope.length, permits pins c.scope[i.val] (x i)=true := by
  exact (restrict_sem pins c formed _).trans (and_congr_right' (rowFits_ofFn pins c.scope x))

theorem condition_vars (pins : Pins) (f : Tables) : (condition pins f).vars=f.vars := by
  simp [condition,CSP.vars,List.flatMap_map]

theorem condition_eval (pins : Pins) (f : Tables) (formed : ∀ c∈f, c.rel.wellFormed=true)
    (a : Nat → Bool) :
    (condition pins f).eval Table.sem a=true ↔
      f.eval Table.sem a=true ∧ ∀ v∈f.vars, permits pins v (a v)=true := by
  have same (c : Constraint Table Nat) (hc : c∈f) :
      (restrict pins c).eval Table.sem a=true ↔ c.eval Table.sem a=true ∧
        ∀ v∈c.scope, permits pins v (a v)=true := by
    unfold Constraint.eval
    apply (restrict_sem pins c (formed c hc) _).trans
    apply and_congr_right'
    change rowFits pins c.scope (c.scope.map a)=true ↔ _
    rw [← List.ofFn_getElem_eq_map, rowFits_ofFn]
    constructor
    · intro h v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
      exact h ⟨i,hi⟩
    · intro h i
      exact h _ (List.getElem_mem i.isLt)
  simp only [condition,CSP.eval,List.all_eq_true,List.forall_mem_map]
  constructor
  · intro model
    refine ⟨fun c hc => ((same c hc).mp (model c hc)).1,fun v hv => ?_⟩
    obtain ⟨c,hc,member⟩ := List.mem_flatMap.mp hv
    exact ((same c hc).mp (model c hc)).2 v member
  · rintro ⟨model,pinned⟩ c hc
    exact (same c hc).mpr ⟨model c hc,
      fun v hv => pinned v (List.mem_flatMap.mpr ⟨c,hc,hv⟩)⟩

private theorem fixed_agreement (pins : Pins) (c : Constraint Table Nat)
    {x y : Fin c.scope.length → Bool}
    (hx : ∀ i : Fin c.scope.length, permits pins c.scope[i.val] (x i)=true)
    (hy : ∀ i : Fin c.scope.length, permits pins c.scope[i.val] (y i)=true)
    {i : Fin c.scope.length} {p : Nat × Bool} (used : p∈pins) (there : p.1=c.scope[i.val]) :
    x i=y i :=
  ((permits_iff ..).mp (hx i) p used there).trans (((permits_iff ..).mp (hy i) p used there).symm)

theorem restrict_exchange (pins : Pins) (c : Constraint Table Nat) (formed : c.rel.wellFormed=true)
    (original : IsEvenDeltaMatroid (Allowed c)) (present : (Allowed (restrict pins c)).Nonempty) :
    IsEvenDeltaMatroid (Allowed (restrict pins c)) := by
  refine ⟨⟨present,?_⟩,?_⟩
  · intro x y hx hy i diff
    obtain ⟨localX,pinsX⟩ := (restrict_allowed pins c formed x).mp hx
    obtain ⟨localY,pinsY⟩ := (restrict_allowed pins c formed y).mp hy
    obtain ⟨j,other,move⟩ := original.isDeltaMatroid.exchange localX localY diff
    refine ⟨j,other,(restrict_allowed pins c formed _).mpr ⟨move,?_⟩⟩
    intro k
    by_cases used : k∈({i,j} : Finset (Fin c.scope.length))
    · apply (permits_iff ..).mpr
      intro p hp same
      have eq := fixed_agreement pins c pinsX pinsY hp same
      simp only [Finset.mem_insert,Finset.mem_singleton] at used
      rcases used with rfl | rfl
      · exact (diff eq).elim
      · exact (other eq).elim
    · rw [flipOn_apply_of_notMem used]
      exact pinsX k
  · intro x y hx hy
    exact original.parity_eq ((restrict_allowed pins c formed x).mp hx).1
      ((restrict_allowed pins c formed y).mp hy).1

theorem restrict_repairs (pins : Pins) (c : Constraint Table Nat) (formed : c.rel.wellFormed=true)
    (width : c.scope.length≤4)
    (uniform : ∀ x∈Allowed c, parityOn Finset.univ x=false)
    (hit : ∃ p∈pins, p.1∈c.scope) (present : (Allowed (restrict pins c)).Nonempty) :
    IsEvenDeltaMatroid (Allowed (restrict pins c)) := by
  obtain ⟨p,used,known⟩ := hit
  obtain ⟨i,hi,atIndex⟩ := List.mem_iff_getElem.mp known
  let fixed : Fin c.scope.length := ⟨i,hi⟩
  apply parity_exchange_distance present
  · intro x hx y hy
    exact (uniform x ((restrict_allowed pins c formed x).mp hx).1).trans
      (uniform y ((restrict_allowed pins c formed y).mp hy).1).symm
  · intro x hx y hy
    have eq : x fixed=y fixed :=
      fixed_agreement pins c ((restrict_allowed pins c formed x).mp hx).2
        ((restrict_allowed pins c formed y).mp hy).2 used atIndex.symm
    have subset : (Finset.univ.filter fun i : Fin c.scope.length => x i≠y i) ⊆
        (Finset.univ.erase fixed) := by
      intro j hj
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj
      exact Finset.mem_erase.mpr ⟨fun same => hj (same ▸ eq),Finset.mem_univ _⟩
    have cap := Finset.card_le_card subset
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at cap
    exact cap.trans (by omega)

theorem allowed_present (c : Constraint Table Nat) (formed : c.rel.wellFormed=true)
    (arity : c.rel.arity=c.scope.length) (nonempty : c.rel.rows≠[]) : (Allowed c).Nonempty := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
  have length := (Table.wellFormed_eq_true.mp formed r hr).trans arity
  have p := Table.sem_eq_true.mpr ⟨formed,hr⟩
  change ∃ a : Fin c.scope.length → Bool, c.rel.sem (List.ofFn a)=true
  rw [← length]
  exact ⟨r.get,by simpa using p⟩

def bad (f : Tables) : Tables := f.filter fun c => !c.rel.rows.isEmpty && !checkConstraint c

def selected (f : Tables) : List Nat :=
  (nameFormula ((bad f).map fun c => c.scope.headD 0)).distinctVars

theorem selected_count (f : Tables) : (selected f).length≤(bad f).length := by
  rw [selected,CNF.length_distinctVars]
  exact (CNF.numVars_le_length_vars _).trans (by simp [nameFormula_vars])

theorem selected_cover (f : Tables) (scopes : ∀ c∈f, c.scope≠[])
    {c : Constraint Table Nat} (used : c∈f) (nonempty : c.rel.rows≠[])
    (rejected : checkConstraint c=false) : ∃ v∈c.scope, v∈selected f := by
  have listed : c∈bad f := by simp [bad,used,rejected,nonempty]
  refine ⟨c.scope.headD 0,?_,?_⟩
  · cases eq : c.scope with
    | nil => exact (scopes c used eq).elim
    | cons head tail => simp
  · simp only [selected,CNF.mem_distinctVars,nameFormula_vars]
    exact List.mem_map_of_mem listed

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
