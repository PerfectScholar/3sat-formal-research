import ResidualAffineCoverProjectedTriangleSharedTorso
import ResidualColourPaletteBoundaryGateBackboneNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 5500
set_option maxHeartbeats 640000

abbrev Names := SourceBackdoor.Names

def ordered (f : CNF Nat) : Names := f.distinctVars.insertionSort (· ≤ ·)

def scope (f : CNF Nat) : Backbone.Scope :=
  (GuardImplicationTable.build (SourceTorso.binaryRows f),ordered f)

def table (f : CNF Nat) : Backbone.Table := Backbone.entries (scope f)

def quotient (f : CNF Nat) : CNF Nat := Backbone.rewrite (table f,f)

theorem quotient_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (quotient f).eval a = f.eval (Backbone.restore (table f) a) :=
  Backbone.rewrite_exact (table f) f a

theorem restores_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    Backbone.restore (table f) a = a := by
  have cut : (SourceTorso.binaryRows f).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (SourceTorso.mem_binary.mp hr).1
  exact Backbone.restore_model (fun r hr => (SourceTorso.mem_binary.mp hr).2) (ordered f) cut

theorem quotient_exact (f : CNF Nat) : (quotient f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨Backbone.restore (table f) a,(quotient_pointwise f a).symm.trans model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(quotient_pointwise f a).trans (by simpa only [restores_model model] using model)⟩

theorem quotient_projection (f : CNF Nat) (ns : Names) (a : Nat → Bool) :
    (∃ b,(quotient f).eval b = true ∧
      GuardedCoreProjection.Agree ns (Backbone.restore (table f) b) a) ↔
    GuardedCoreProjection.Projects f ns a := by
  constructor
  · rintro ⟨b,value,agree⟩
    exact ⟨_,(quotient_pointwise f b).symm.trans value,agree⟩
  · rintro ⟨b,value,agree⟩
    have id := restores_model value
    exact ⟨b,(quotient_pointwise f b).trans (by rw [id]; exact value),by rw [id]; exact agree⟩

private def readings (t : Backbone.Table) (r : Clause Nat) : List Backbone.View :=
  r.map (fun l => Backbone.view (t,l))

private def freeRows (xs : List Backbone.View) : List Backbone.View :=
  xs.filter (fun v => !v.1.isSome)

private theorem row_origin {f : CNF Nat} {r : Clause Nat} (used : r ∈ quotient f) :
    ∃ old ∈ f,r = ((freeRows (readings (table f) old)).map Prod.snd).dedup := by
  obtain ⟨old,inside,hit⟩ := List.mem_filterMap.mp (List.mem_filter.mp used).1
  change Backbone.residual (readings (table f) old) = some r at hit
  unfold Backbone.residual at hit
  split at hit
  · contradiction
  · exact ⟨old,inside,(Option.some.inj hit).symm⟩

private theorem reading_bound (t : Backbone.Table) (r : Clause Nat) :
    (((freeRows (readings t r)).map Prod.snd).dedup).length ≤ r.length := by
  have filter : (freeRows (readings t r)).Sublist (readings t r) := List.filter_sublist
  have dedup := (List.dedup_sublist ((freeRows (readings t r)).map Prod.snd)).length_le
  exact dedup.trans ((List.length_map ..).le.trans (filter.length_le.trans (List.length_map ..).le))

theorem quotient_width {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ quotient f,r.length ≤ 3 := by
  intro r used
  obtain ⟨old,ho,rfl⟩ := row_origin used
  exact (reading_bound (table f) old).trans (wide old ho)

def Protected (t : Backbone.Table) (xs : Names) (r : Clause Nat) : Prop :=
  ∃ l ∈ r,(Backbone.view (t,l)).1.isSome = true ∨ (Backbone.view (t,l)).2.1 ∈ xs

theorem cover_on_image {f : CNF Nat} {xs : Names} (wide : ∀ r ∈ f,r.length ≤ 3)
    (covered : ∀ r ∈ f,r.length = 3 → Protected (table f) xs r) :
    SourceBackdoor.Cover (SourceBackdoor.supports (quotient f)) xs := by
  intro support used
  obtain ⟨r,hr,three,rfl⟩ := SourceBackdoor.supports_mem.mp used
  obtain ⟨old,ho,image⟩ := row_origin hr
  let items := readings (table f) old
  let free := freeRows items
  let mapped := free.map Prod.snd
  have eq : r = mapped.dedup := image
  have tight : mapped.dedup.length = 3 := (congrArg List.length eq).symm.trans three
  have m : mapped.dedup.length ≤ mapped.length := (List.dedup_sublist _).length_le
  have sub : free.Sublist items := List.filter_sublist
  have a := sub.length_le
  have lengthM : mapped.length = free.length := List.length_map ..
  have originalLength : items.length = old.length := List.length_map ..
  have cap := wide old ho
  have before : old.length = 3 := by omega
  have all : free = items := sub.eq_of_length (by omega)
  have clean : mapped.dedup = mapped := (List.dedup_sublist _).eq_of_length (by omega)
  obtain ⟨l,hl,witness⟩ := covered old ho before
  have inItems : Backbone.view (table f,l) ∈ items := List.mem_map_of_mem hl
  have inFree : Backbone.view (table f,l) ∈ free := all.symm ▸ inItems
  have unfixed : (Backbone.view (table f,l)).1.isSome = false := by
    have kept := (List.mem_filter.mp inFree).2
    change (!(Backbone.view (table f,l)).1.isSome) = true at kept
    simpa only [Bool.not_eq_true'] using kept
  have inMapped : (Backbone.view (table f,l)).2 ∈ mapped := List.mem_map_of_mem inFree
  rw [eq,clean]
  exact ⟨(Backbone.view (table f,l)).2.1,List.mem_map_of_mem inMapped,
    witness.resolve_left (fun h => Bool.false_ne_true (unfixed.symm.trans h))⟩

private theorem ordered_zero {f : CNF Nat} (seen : 0 ∈ f.distinctVars) :
    ∃ tail,ordered f = 0 :: tail := by
  have sorted : (ordered f).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have contains : 0 ∈ ordered f := (List.perm_insertionSort ..).mem_iff.mpr seen
  cases h : ordered f with
  | nil => simp [h] at contains
  | cons x rest =>
    have pair := List.pairwise_cons.mp (h ▸ sorted)
    have eq : x = 0 := by
      rcases List.mem_cons.mp (h ▸ contains) with yes | next
      · exact yes.symm
      · exact Nat.eq_zero_of_le_zero (pair.1 _ next)
    exact ⟨rest,by simp [eq]⟩

theorem lookup_entry (s : Backbone.Scope) {x : Nat} (seen : x ∈ s.2) :
    Backbone.lookup (Backbone.entries s,x) = Backbone.choose (s,x) := by
  unfold Backbone.lookup
  cases found : (Backbone.entries s).find? (fun e => e.1 == x) with
  | none =>
    have item : (x,Backbone.choose (s,x)) ∈ Backbone.entries s := List.mem_map_of_mem seen
    have absent := List.find?_eq_none.mp found (x,Backbone.choose (s,x)) item
    simp at absent
  | some item =>
    have picked := List.find?_some (p := fun e : Nat × Backbone.Datum => e.1 == x) (a := item) found
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have same : v = x := beq_iff_eq.mp picked
    subst v
    simp

theorem represented_by_zero_or_fixed {f : CNF Nat} {x : Nat} (seen : x ∈ f.distinctVars)
    (root : 0 ∈ f.distinctVars)
    (same : Backbone.equivalent (scope f).1 x 0 = true) (sign : Bool) :
    (Backbone.view (table f,(x,sign))).1.isSome = true ∨
      (Backbone.view (table f,(x,sign))).2.1 = 0 := by
  have listed : x ∈ (scope f).2 := (List.perm_insertionSort ..).mem_iff.mpr seen
  have answer := lookup_entry (scope f) listed
  obtain ⟨tail,first⟩ := ordered_zero root
  have starts : (scope f).2 = 0 :: tail := first
  unfold Backbone.view table
  rw [answer]
  unfold Backbone.choose
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · have normal : (Backbone.representative (scope f,x)).1 = 0 := by
        unfold Backbone.representative
        simp [starts,same]
      cases sign
      · exact Or.inr normal
      · exact Or.inr normal

def attempt (f : CNF Nat) : Option Bool := SourceBackdoor.attempt (quotient f)

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable :=
  (SourceBackdoor.attempt_exact hit).trans (quotient_exact f)

theorem attempt_with_one {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3)
    (covered : ∀ r ∈ f,r.length = 3 → Protected (table f) [0] r) :
    ∃ b,attempt f = some b := by
  have width := quotient_width wide
  unfold attempt
  cases h : quotient f with
  | nil =>
    apply SourceBackdoor.attempt_total (h ▸ width)
    refine ⟨[],?_,Nat.zero_le _⟩
    intro _ used
    obtain ⟨r,hr,_,_⟩ := SourceBackdoor.supports_mem.mp used
    exact (List.not_mem_nil hr).elim
  | cons r tail =>
    apply SourceBackdoor.attempt_total (h ▸ width)
    have budget : 1 ≤ SourceBackdoor.budget (r :: tail) := by
      unfold SourceBackdoor.budget
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simp)
    have cover := cover_on_image wide covered
    exact ⟨[0],h ▸ cover,budget⟩

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => SharedTorso.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => SharedTorso.run_exact) hit

theorem run_preserves {f : CNF Nat} {b : Bool} (old : SharedTorso.run f = some b) : run f = some b := by
  cases new : attempt f with
  | none => simp [run,new,old]
  | some r =>
    have eq : r = b := Bool.eq_iff_iff.mpr ((attempt_exact new).trans (SharedTorso.run_exact old).symm)
    simp [run,new,eq]

private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev S := encPair GuardImplicationTable.encOracle V
private abbrev L := BatchBinary.encLit
private abbrev T := encList (encPair N (encPair (encOption B) L))

theorem ordered_poly : ComputableInPolyTime ordered C V := by
  let context := encPair C N
  exact insertionSortWithInput (r := fun (_ : CNF Nat) a b => a ≤ b)
    (CNF.computableInPolyTime_distinctVars N) (binary_le' (fst context N).snd' (snd context N))

theorem scope_poly : ComputableInPolyTime scope C S :=
  (GuardImplicationTable.build_poly.comp SourceTorso.binary_rows_poly).prod ordered_poly

theorem table_poly : ComputableInPolyTime table C T := Backbone.entries_poly.comp scope_poly

theorem quotient_poly : ComputableInPolyTime quotient C C :=
  Backbone.rewrite_poly.comp (table_poly.prod id')

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) := SourceBackdoor.attempt_poly.comp quotient_poly

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly SharedTorso.run_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient
