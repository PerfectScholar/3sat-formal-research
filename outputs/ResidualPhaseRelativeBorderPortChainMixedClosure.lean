import ResidualPhaseRelativeBorderPortChainAffineFrameNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

structure FewerRows (c d : Constraint Table Nat) : Prop where
  scope : c.scope=d.scope
  arity : c.rel.arity=d.rel.arity
  rows : c.rel.rows.Sublist d.rel.rows

abbrev Below (g f : Tables) := List.Forall₂ FewerRows g f

theorem below_refl (f : Tables) : Below f f := by
  induction f with
  | nil => exact List.Forall₂.nil
  | cons c tail ih => exact List.Forall₂.cons ⟨rfl,rfl,List.Sublist.refl _⟩ ih

theorem below_trans {f g z : Tables} (fg : Below f g) (gz : Below g z) : Below f z := by
  induction fg generalizing z with
  | nil =>
    cases gz
    exact List.Forall₂.nil
  | cons a tail ih =>
    cases gz with
    | cons b rest =>
      exact List.Forall₂.cons ⟨a.scope.trans b.scope,a.arity.trans b.arity,a.rows.trans b.rows⟩ (ih rest)

def volume (f : Tables) : Nat := (f.map (fun c => c.rel.rows.length)).sum

theorem volume_le {g f : Tables} (smaller : Below g f) : volume g≤volume f := by
  induction smaller with
  | nil => rfl
  | cons a _ ih => exact Nat.add_le_add a.rows.length_le ih

theorem eq_of_same_volume {g f : Tables} (smaller : Below g f) (same : volume g=volume f) : g=f := by
  induction smaller with
  | nil => rfl
  | @cons c d gt ft h rest ih =>
    have a := h.rows.length_le
    have b := volume_le rest
    change c.rel.rows.length+volume gt=d.rel.rows.length+volume ft at same
    have data : c.rel.rows=d.rel.rows := h.rows.eq_of_length (by omega)
    have localEq : c=d := by
      obtain ⟨⟨arityC,rowsC⟩,scopeC⟩ := c
      obtain ⟨⟨arityD,rowsD⟩,scopeD⟩ := d
      cases h.scope
      cases h.arity
      cases data
      rfl
    rw [localEq,ih (by omega)]

theorem below_origin {g f : Tables} (smaller : Below g f) {c : Constraint Table Nat}
    (used : c∈g) : ∃ d∈f, FewerRows c d := by
  induction smaller with
  | nil => simp at used
  | @cons head d gt ft h rest ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · exact ⟨d,List.mem_cons_self,h⟩
    · obtain ⟨q,hq,older⟩ := ih tail
      exact ⟨q,List.mem_cons_of_mem _ hq,older⟩

theorem below_formed {g f : Tables} (smaller : Below g f) (formed : ∀ c∈f, c.rel.wellFormed=true) :
    ∀ c∈g, c.rel.wellFormed=true := by
  intro c hc
  obtain ⟨d,hd,h⟩ := below_origin smaller hc
  apply Table.wellFormed_eq_true.mpr
  intro w hw
  rw [h.arity]
  exact Table.wellFormed_eq_true.mp (formed d hd) w (h.rows.subset hw)

theorem below_width {g f : Tables} (smaller : Below g f) (width : ∀ c∈f, c.scope.length≤3) :
    ∀ c∈g, c.scope.length≤3 := by
  intro c hc
  obtain ⟨d,hd,h⟩ := below_origin smaller hc
  rw [h.scope]
  exact width d hd

def byBinary (f : Tables) : Tables := BinaryInterface.trim (ProjectedPins.shadow f) f

def byAffine (f : Tables) : Tables := AffineFrame.trim (AffineFrame.board f) f

def step (f : Tables) : Tables := byAffine (byBinary f)

theorem binary_below (f : Tables) : Below (byBinary f) f := by
  unfold byBinary BinaryInterface.trim
  generalize ProjectedPins.shadow f=q
  induction f with
  | nil => exact List.Forall₂.nil
  | cons c rest ih => exact List.Forall₂.cons ⟨rfl,rfl,List.filter_sublist⟩ ih

theorem affine_below (f : Tables) : Below (byAffine f) f := by
  unfold byAffine AffineFrame.trim
  generalize AffineFrame.board f=q
  induction f with
  | nil => exact List.Forall₂.nil
  | cons c rest ih => exact List.Forall₂.cons ⟨rfl,rfl,List.filter_sublist⟩ ih

theorem step_below (f : Tables) : Below (step f) f :=
  below_trans (affine_below _) (binary_below _)

theorem step_decreases {f : Tables} (moves : step f≠f) : volume (step f)<volume f := by
  apply Nat.lt_of_le_of_ne (volume_le (step_below f))
  exact fun eq => moves (eq_of_same_volume (step_below f) eq)

theorem binary_exact {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true) (a : Nat → Bool) :
    (byBinary f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  constructor
  · intro model
    apply List.all_eq_true.mpr
    intro c hc
    have hit := (Table.sem_eq_true.mp (List.all_eq_true.mp model _ (List.mem_map_of_mem hc))).2
    exact Table.sem_eq_true.mpr ⟨formed c hc,(List.mem_filter.mp hit).1⟩
  · intro model
    exact (BinaryInterface.trim_point (ProjectedPins.shadow_binary _) (ProjectedPins.shadow_sound model) formed).mpr model

theorem step_exact {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true) (a : Nat → Bool) :
    (step f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  have binaryForm := below_formed (binary_below f) formed
  exact (AffineFrame.trim_exact binaryForm a).trans (binary_exact formed a)

theorem step_fixed_iff (f : Tables) : step f=f ↔ byBinary f=f ∧ byAffine f=f := by
  constructor
  · intro h
    have L := volume_le (binary_below f)
    have R := volume_le (affine_below (byBinary f))
    change volume (step f)≤volume (byBinary f) at R
    rw [h] at R
    have bin := eq_of_same_volume (binary_below f) (Nat.le_antisymm L R)
    exact ⟨bin,by simpa only [step,bin] using h⟩
  · rintro ⟨bin,aff⟩
    simp only [step,bin,aff]

def close (f : Tables) : Tables := step^[volume f] f

theorem iterate_below (f : Tables) (n : Nat) : Below (step^[n] f) f := by
  induction n with
  | zero => exact below_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact below_trans (step_below _) ih

theorem close_below (f : Tables) : Below (close f) f := iterate_below f _

private theorem fixed_after (f : Tables) (n : Nat) (enough : volume f≤n) :
    step (step^[n] f)=step^[n] f := by
  induction n generalizing f with
  | zero =>
    change step f=f
    by_contra moves
    have less := step_decreases moves
    omega
  | succ n ih =>
    by_cases already : step f=f
    · simpa only [Function.iterate_fixed already] using already
    · rw [Function.iterate_succ_apply]
      exact ih (step f) (by have less := step_decreases already; omega)

theorem close_fixed (f : Tables) : byBinary (close f)=close f ∧ byAffine (close f)=close f :=
  (step_fixed_iff _).mp (fixed_after f _ le_rfl)

theorem close_exact {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true) (a : Nat → Bool) :
    (close f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  have grows (n : Nat) : (step^[n] f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have now := below_formed (iterate_below f n) formed
      exact (step_exact now a).trans ih
  exact grows _

def inspect (f : Tables) : Option Bool :=
  match BinaryExact.direct f with
  | some b => some b
  | none => AffineFrame.screen f

def solve (net : Network) : Option Bool :=
  if narrow net then
    match inspect (close (BinaryExact.unlifted net)) with
    | some b => some b
    | none => AffineFrame.solve net
  else none

theorem inspect_sound {f : Tables} (width : ∀ c∈f, c.scope.length≤3) {b : Bool}
    (answer : inspect f=some b) : b=true ↔ f.Satisfiable Table.sem := by
  cases why : BinaryExact.direct f with
  | none => exact AffineFrame.screen_sound width (by simpa [inspect,why] using answer)
  | some v =>
    exact BinaryExact.direct_sound width (why.trans (by simpa [inspect,why] using answer))

private theorem unlifted_shape {net : Network} (thin : narrow net=true) :
    ∀ c∈BinaryExact.unlifted net, c.rel.wellFormed=true ∧ c.scope.length≤3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hd
  have width := (narrow_iff net).mp thin gs used
  exact ⟨Support.reduce_formed width,(Support.reduce_scope _).length_le.trans width⟩

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    cases hit : inspect (close (BinaryExact.unlifted net)) with
    | none => exact AffineFrame.solve_sound (by simpa [hit] using answer)
    | some v =>
      have h : inspect (close (BinaryExact.unlifted net))=some b := hit.trans (by simpa [hit] using answer)
      have raw := unlifted_shape thin
      have width := below_width (close_below _) (fun _ hd => (raw _ hd).2)
      exact (inspect_sound width h).trans
        ((exists_congr (close_exact (fun _ hc => (raw _ hc).1))).trans (BinaryExact.unlifted_exact thin))
  · simp at answer

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure
