import ResidualPhaseRelativeBorderPortChainOverlapSubsumption
import ResidualPhaseRelativeBorderPortChainMixedClosureOrder

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open MixedClosure (Below volume below_refl below_trans volume_le eq_of_same_volume)

def round (extra : Tables → Tables) (f : Tables) : Tables := extra (MixedClosure.step f)

def saturate (extra : Tables → Tables) (f : Tables) : Tables := (round extra)^[volume f] f

theorem round_below {extra : Tables → Tables} (sub : ∀ f, Below (extra f) f) (f : Tables) :
    Below (round extra f) f :=
  below_trans (sub (MixedClosure.step f)) (MixedClosure.step_below f)

private theorem iterate_below {extra : Tables → Tables} (sub : ∀ f, Below (extra f) f)
    (f : Tables) (n : Nat) : Below ((round extra)^[n] f) f := by
  induction n with
  | zero => exact below_refl f
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact below_trans (round_below sub _) ih

theorem saturate_below {extra : Tables → Tables} (sub : ∀ f, Below (extra f) f) (f : Tables) :
    Below (saturate extra f) f := iterate_below sub f _

private theorem round_fixed {extra : Tables → Tables} (sub : ∀ f, Below (extra f) f) (f : Tables) :
    round extra (saturate extra f)=saturate extra f := by
  have strict (g : Tables) (move : round extra g≠g) : volume (round extra g)<volume g :=
    lt_of_le_of_ne (volume_le (round_below sub g)) (fun eq => move (eq_of_same_volume (round_below sub g) eq))
  have bound (n : Nat) (g : Tables) (fits : volume g≤n) :
      round extra ((round extra)^[n] g)=(round extra)^[n] g := by
    induction n generalizing g with
    | zero =>
      change round extra g=g
      by_contra move
      have := strict g move
      omega
    | succ n ih =>
      by_cases already : round extra g=g
      · simpa only [Function.iterate_fixed already] using already
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have := strict g already; omega)
  exact bound _ _ le_rfl

theorem saturate_fixed {extra : Tables → Tables} (sub : ∀ f, Below (extra f) f) (f : Tables) :
    let g := saturate extra f
    MixedClosure.byBinary g=g ∧ MixedClosure.byAffine g=g ∧ extra g=g := by
  let g := saturate extra f
  have composer := round_fixed sub f
  change extra (MixedClosure.step g)=g at composer
  have less := volume_le (MixedClosure.step_below g)
  have more := volume_le (sub (MixedClosure.step g))
  rw [composer] at more
  have fixed : MixedClosure.step g=g :=
    eq_of_same_volume (MixedClosure.step_below g) (Nat.le_antisymm less more)
  obtain ⟨binary,affine⟩ := (MixedClosure.step_fixed_iff _).mp fixed
  exact ⟨binary,affine,by simpa only [fixed] using composer⟩

private theorem joined_mono {g f : Tables} (sub : Below g f) :
    Below (round Overlap.refine g) (round Overlap.refine f) :=
  overlap_mono (MixedClosure.affine_mono (MixedClosure.binary_mono sub))

private theorem survives {extra : Tables → Tables} (sub : ∀ f, Below (extra f) f)
    (compare : ∀ t, AlignedTables t → Below (round Overlap.refine t) (round extra t))
    {g f : Tables} (inclusion : Below g f) (legal : AlignedTables f) (fixed : round Overlap.refine g=g) :
    Below g (saturate extra f) := by
  have keeps (n : Nat) : Below g ((round extra)^[n] f) := by
    induction n with
    | zero => exact inclusion
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have smaller := joined_mono ih
      rw [fixed] at smaller
      exact below_trans smaller (compare _ (below_aligned (iterate_below sub f n) legal))
  exact keeps _

def reduced (f : Tables) : Tables := saturate ScopeConjunction.refineTables f

def joined (f : Tables) : Tables := saturate Overlap.refine f

theorem joined_le_reduced {f : Tables} (legal : AlignedTables f) : Below (joined f) (reduced f) :=
  survives ScopeConjunction.refine_below
    (fun t good => overlap_le_scope (below_aligned (MixedClosure.step_below t) good))
    (saturate_below Overlap.refine_below f) legal (round_fixed Overlap.refine_below f)

theorem joined_eq_when_live {f : Tables} (legal : AlignedTables f) (width : ∀ c∈f, c.scope.length≤3)
    (live : hasEmpty (reduced f)=false) : joined f=reduced f := by
  let g := reduced f
  have sub : Below g f := saturate_below ScopeConjunction.refine_below f
  obtain ⟨binary,affine,scope⟩ := saturate_fixed ScopeConjunction.refine_below f
  have overlap : Overlap.refine g=g :=
    (refine_eq_of_binary_fixed (below_aligned sub legal) (MixedClosure.below_width sub width) live binary).trans scope
  have fixed : round Overlap.refine g=g := by
    rw [round,(MixedClosure.step_fixed_iff g).mpr ⟨binary,affine⟩,overlap]
  have forward := joined_le_reduced legal
  have reverse : Below (reduced f) (joined f) :=
    survives Overlap.refine_below (fun t _ => below_refl _) sub legal fixed
  exact eq_of_same_volume forward (Nat.le_antisymm (volume_le forward) (volume_le reverse))

private theorem retain_empty {f g : Tables} (sub : Below g f) (empty : hasEmpty f=true) :
    hasEmpty g=true := by
  induction sub with
  | nil => simp [hasEmpty] at empty
  | @cons c d gs fs here _ ih =>
    change (d.rel.rows.isEmpty || hasEmpty fs)=true at empty
    change (c.rel.rows.isEmpty || hasEmpty gs)=true
    have one : d.rel.rows.isEmpty=true ∨ hasEmpty fs=true := by
      simpa only [Bool.or_eq_true] using empty
    rcases one with hd | rest
    · have z : d.rel.rows=[] := by simpa using hd
      have zero : c.rel.rows=[] := by simpa [z] using here.rows.length_le
      simp [zero]
    · simp [ih rest]

def decideTables (f : Tables) : Option Bool := MixedClosure.inspect (reduced f)

theorem decideTables_equivalent {f : Tables} (legal : AlignedTables f) (width : ∀ c∈f, c.scope.length≤3) :
    decideTables f=MixedClosure.inspect (joined f) := by
  cases result : hasEmpty (reduced f)
  · rw [decideTables,joined_eq_when_live legal width result]
  · have both := retain_empty (joined_le_reduced legal) result
    simp [decideTables,MixedClosure.inspect,BinaryExact.direct,result,both]

theorem reduced_exact {f : Tables} (legal : AlignedTables f) (a : Nat → Bool) :
    (reduced f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  have iterates (n : Nat) :
      ((round ScopeConjunction.refineTables)^[n] f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step : ∀ c∈((round ScopeConjunction.refineTables)^[n] f), c.rel.wellFormed=true :=
        MixedClosure.below_formed (iterate_below ScopeConjunction.refine_below f n)
          (fun c hc => (legal c hc).formed)
      have refined := ScopeConjunction.refine_exact
        (MixedClosure.below_formed (MixedClosure.step_below _) step) a
      exact refined.trans ((MixedClosure.step_exact step a).trans ih)
  exact iterates _

theorem decideTables_sound {f : Tables} (legal : AlignedTables f) (width : ∀ c∈f, c.scope.length≤3)
    {b : Bool} (answer : decideTables f=some b) : b=true ↔ f.Satisfiable Table.sem :=
  (MixedClosure.inspect_sound
    (MixedClosure.below_width (saturate_below ScopeConjunction.refine_below f) width) answer).trans
      (exists_congr (reduced_exact legal))

private theorem unlifted_shape {net : Network} (thin : narrow net=true) :
    ∀ c∈BinaryExact.unlifted net, Aligned c ∧ c.scope.length≤3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hd
  have width := (narrow_iff net).mp thin gs used
  have retains := Support.reduce_scope (table gs)
  exact ⟨⟨Support.reduce_formed width,rfl,retains.nodup (scope_nodup gs)⟩,
    retains.length_le.trans width⟩

def solve (net : Network) : Option Bool :=
  if narrow net then
    match decideTables (BinaryExact.unlifted net) with
    | some b => some b
    | none => ScopeConjunction.solve net
  else none

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    cases hit : decideTables (BinaryExact.unlifted net) with
    | none => exact ScopeConjunction.solve_sound (by simpa [hit] using answer)
    | some verdict =>
      have selected : decideTables (BinaryExact.unlifted net)=some b :=
        hit.trans (by simpa [hit] using answer)
      exact (decideTables_sound (fun _ hc => (unlifted_shape thin _ hc).1)
        (fun _ hc => (unlifted_shape thin _ hc).2) selected).trans (BinaryExact.unlifted_exact thin)
  · simp at answer

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption
