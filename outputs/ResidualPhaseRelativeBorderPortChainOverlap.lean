import ResidualPhaseRelativeBorderPortChainScopeConjunctionNative
import ResidualPhaseRelativeBorderPortChainBlindTriplesNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

def read (c : Constraint Table Nat) (w : List Bool) : Nat → Bool :=
  SAT.assignment (nameFormula c.scope) w

def agree (c : Constraint Table Nat) (w : List Bool) (d : Constraint Table Nat) (z : List Bool) : Bool :=
  d.scope.all fun v => !c.scope.contains v || (read c w v == read d z v)

def supported (c : Constraint Table Nat) (w : List Bool) (d : Constraint Table Nat) : Bool :=
  d.rel.rows.any (agree c w d)

def refineTable (f : Tables) (c : Constraint Table Nat) : Constraint Table Nat :=
  ⟨⟨c.rel.arity,c.rel.rows.filter (fun w => f.all (supported c w))⟩,c.scope⟩

def refine (f : Tables) : Tables := f.map (refineTable f)

private theorem read_model (c : Constraint Table Nat) (a : Nat → Bool) {v : Nat} (used : v ∈ c.scope) :
    read c (c.scope.map a) v = a v := by
  simpa only [read,nameFormula_vars] using
    SAT.assignment_vars_map (nameFormula c.scope) a (v := v)
      (by simpa only [nameFormula_vars] using used)

theorem agree_iff {c d : Constraint Table Nat} {w z : List Bool} :
    agree c w d z = true ↔ ∀ v ∈ d.scope, v ∈ c.scope → read c w v = read d z v := by
  simp only [agree,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro h v hd hc
    exact (h v hd).resolve_left (by simpa using hc)
  · intro h v hd
    by_cases hc : v ∈ c.scope
    · exact Or.inr (h v hd hc)
    · exact Or.inl (by simpa using hc)

theorem supported_model {d : Constraint Table Nat} {a : Nat → Bool} (satisfies : d.eval Table.sem a=true)
    (c : Constraint Table Nat) : supported c (c.scope.map a) d=true := by
  apply List.any_eq_true.mpr
  refine ⟨d.scope.map a,(Table.sem_eq_true.mp satisfies).2,agree_iff.mpr ?_⟩
  intro v hd hc
  exact (read_model c a hc).trans (read_model d a hd).symm

theorem refine_below (f : Tables) : MixedClosure.Below (refine f) f := by
  unfold refine
  generalize f = whole
  suffices ∀ qs : Tables, MixedClosure.Below (qs.map (refineTable whole)) qs from this _
  intro qs
  induction qs with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons ⟨rfl,rfl,List.filter_sublist⟩ ih

theorem refine_exact {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true) (a : Nat → Bool) :
    (refine f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  constructor
  · intro model
    apply List.all_eq_true.mpr
    intro c hc
    have hit := (Table.sem_eq_true.mp (List.all_eq_true.mp model _ (List.mem_map_of_mem hc))).2
    exact Table.sem_eq_true.mpr ⟨formed c hc,(List.mem_filter.mp hit).1⟩
  · intro model
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨d,used,rfl⟩ := List.mem_map.mp hc
    refine Table.sem_eq_true.mpr ⟨?_,List.mem_filter.mpr
      ⟨(Table.sem_eq_true.mp (List.all_eq_true.mp model d used)).2,?_⟩⟩
    · exact Table.wellFormed_eq_true.mpr (fun w hw =>
        Table.wellFormed_eq_true.mp (formed d used) w (List.mem_filter.mp hw).1)
    · exact List.all_eq_true.mpr fun q hq => supported_model (List.all_eq_true.mp model q hq) d

theorem supported_missing_column {c d : Constraint Table Nat} (shape : BlindTriples.IsOmission d)
    (missing : ¬d.scope ⊆ c.scope) (w : List Bool) : supported c w d=true := by
  obtain ⟨ns,removed,len,_,_,rfl⟩ := shape
  have fresh : ∃ v ∈ ns, v ∉ c.scope := by
    by_contra h
    exact missing (fun v hv => by by_contra no; exact h ⟨v,hv,no⟩)
  obtain ⟨v,hv,unused⟩ := fresh
  let d := BlindTriples.omitWord ns removed
  let a : Nat → Bool := fun u => if u=v then !read d removed v else read c w u
  have different : ns.map a ≠ removed := by
    intro equal
    have bit : read d removed v=a v := equal ▸ read_model d a hv
    simp only [a,ite_true] at bit
    cases h : read d removed v <;> simp [h] at bit
  have row : ns.map a ∈ d.rel.rows := List.mem_filter.mpr
    ⟨(mem_bitWords ..).mpr (by simpa using len),bne_iff_ne.mpr different⟩
  refine List.any_eq_true.mpr ⟨_,row,agree_iff.mpr ?_⟩
  intro u hd hc
  have ne : u ≠ v := fun eq => unused (eq ▸ hc)
  exact (show read c w u=a u by simp [a,ne]).trans (read_model d a hd).symm

def Separated (f : Tables) : Prop :=
  ∀ c∈f, ∀ d∈f, c ≠ d → ¬ d.scope ⊆ c.scope

theorem separated_fixed {f : Tables} (shape : ∀ c∈f, BlindTriples.IsOmission c)
    (separated : Separated f) : refine f=f := by
  unfold refine
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro c hc
  have stays : c.rel.rows.filter (fun w => f.all (supported c w))=c.rel.rows := by
    apply List.filter_eq_self.mpr
    intro w hw
    apply List.all_eq_true.mpr
    intro d hd
    by_cases eq : c=d
    · subst d
      exact List.any_eq_true.mpr ⟨w,hw,agree_iff.mpr (fun _ _ _ => rfl)⟩
    · exact supported_missing_column (shape d hd) (separated c hc d hd eq) w
  unfold refineTable
  rw [stays]
  cases c with
  | mk r _ => cases r; rfl

def close (f : Tables) : Tables := refine^[MixedClosure.volume f] f

theorem iterate_below (f : Tables) (n : Nat) : MixedClosure.Below (refine^[n] f) f := by
  induction n with
  | zero => exact MixedClosure.below_refl f
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact MixedClosure.below_trans (refine_below _) ih

theorem close_below (f : Tables) : MixedClosure.Below (close f) f := iterate_below f _

theorem close_fixed (f : Tables) : refine (close f)=close f := by
  have descends (g : Tables) (changes : refine g≠g) : MixedClosure.volume (refine g)<MixedClosure.volume g :=
    lt_of_le_of_ne (MixedClosure.volume_le (refine_below g))
      (fun h => changes (MixedClosure.eq_of_same_volume (refine_below g) h))
  have enough (n : Nat) (g : Tables) (cap : MixedClosure.volume g≤n) :
      refine (refine^[n] g)=refine^[n] g := by
    induction n generalizing g with
    | zero =>
      by_contra h
      have h' := descends g h
      omega
    | succ n ih =>
      by_cases same : refine g=g
      · simpa only [Function.iterate_fixed same] using same
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have := descends g same; omega)
  exact enough _ _ le_rfl

theorem close_exact {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true) (a : Nat → Bool) :
    (close f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  have step (n : Nat) : (refine^[n] f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (refine_exact (MixedClosure.below_formed (iterate_below f n) formed) a).trans ih
  exact step _

theorem separated_close {f : Tables} (shape : ∀ c∈f, BlindTriples.IsOmission c)
    (separated : Separated f) : close f=f :=
  Function.iterate_fixed (separated_fixed shape separated) _

def decideTables (f : Tables) : Option Bool := MixedClosure.inspect (MixedClosure.close (close f))

theorem decideTables_sound {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true)
    (width : ∀ c∈f, c.scope.length≤3) {b : Bool} (answer : decideTables f=some b) :
    b=true ↔ f.Satisfiable Table.sem := by
  have sub := close_below f
  have final := MixedClosure.close_below (close f)
  exact (MixedClosure.inspect_sound (MixedClosure.below_width (MixedClosure.below_trans final sub) width)
    answer).trans (exists_congr fun a =>
    (MixedClosure.close_exact (MixedClosure.below_formed sub formed) a).trans (close_exact formed a))

theorem separated_declines {f : Tables} (shape : ∀ c∈f, BlindTriples.IsOmission c)
    (separated : Separated f) (nonempty : f≠[]) : decideTables f=none := by
  rw [decideTables,separated_close shape separated]
  exact BlindTriples.screens_decline shape nonempty

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap
