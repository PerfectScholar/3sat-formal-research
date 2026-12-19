import ResidualScopeAffineFeedback

namespace CanonicalResidual.ScopeAffineFeedback

open Cslib.Logic.PL Cslib.Complexity
open ScopeConsistency (Tables Below Subtable mass emptyTable)
open ScopeAffineSamples (AffineReads board board_exact visible)
open SameScopeTrim (Table value)

private theorem below_refl (ts : Tables) : Below ts ts :=
  List.forall₂_same.mpr (fun _ _ => ⟨rfl,fun _ h => h⟩)

private theorem below_trans {as bs cs : Tables} (ab : Below as bs) (bc : Below bs cs) : Below as cs := by
  induction ab generalizing cs with
  | nil => cases bc; exact List.Forall₂.nil
  | cons first _ ih =>
    cases bc with
    | cons second rest =>
      exact List.Forall₂.cons ⟨first.1.trans second.1,fun _ h => second.2 (first.2 h)⟩ (ih rest)

theorem board_mono {as bs : Tables} (sub : Below as bs) (a : Nat → Bool)
    (small : ∀ t ∈ as, AffineReads t a) : ∀ t ∈ bs, AffineReads t a := by
  intro t ht
  obtain ⟨u,hu,zipped,kept⟩ := ScopeConsistency.aligned_left sub ht
  refine ScopeAffineSamples.hull_mono zipped ?_ (small u hu)
  intro w hw
  exact ScopeAffineSamples.reads_affine ⟨w,kept hw,fun v _ => by rw [zipped]⟩

private theorem retain_mono {as bs : Tables} (sub : Below as bs) {t u : Table} (related : Subtable t u) :
    Subtable (retain as t) (retain bs u) := by
  refine ⟨related.1,fun w kept => ?_⟩
  obtain ⟨row,check⟩ := List.mem_filter.mp kept
  obtain ⟨pairing,hull⟩ := Bool.and_eq_true_iff.mp check
  have overlap : ScopeConsistency.supported bs u w = true := by
    apply (ScopeConsistency.supported_exact ..).mpr
    intro q hq
    obtain ⟨p,hp,same,rows⟩ := ScopeConsistency.aligned_left sub hq
    obtain ⟨z,hz,joint⟩ := (ScopeConsistency.supported_exact ..).mp pairing p hp
    exact ⟨z,rows hz,by simpa only [ScopeConsistency.agrees,related.1,same] using joint⟩
  have sharedHull : testWord (projectFor (board bs) u) u w = true := by
    obtain ⟨b,good,pin⟩ := (testWord_exact (board as) t w).mp hull
    let a := b ∘ visible
    have inside := (board_exact as a).mp ⟨b,good,fun _ => rfl⟩
    obtain ⟨c,large,visibleBits⟩ := (board_exact bs a).mpr (board_mono sub a inside)
    refine (testWord_exact (board bs) u w).mpr ⟨c,large,fun v hv => (visibleBits v).trans ?_⟩
    have old := pin v (related.1.symm ▸ hv)
    simpa only [a,Function.comp_apply,related.1] using old
  exact List.mem_filter.mpr ⟨related.2 row,Bool.and_eq_true_iff.mpr ⟨overlap,sharedHull⟩⟩

theorem advance_mono {as bs : Tables} (sub : Below as bs) : Below (advance as) (advance bs) := by
  have maps {ys zs : Tables} (align : Below ys zs) : Below (ys.map (retain as)) (zs.map (retain bs)) := by
    induction align with
    | nil => exact List.Forall₂.nil
    | cons related _ ih => exact List.Forall₂.cons (retain_mono sub related) ih
  exact maps sub

theorem advance_below (ts : Tables) : Below (advance ts) ts := by
  have maps (qs : Tables) : Below (qs.map (retain ts)) qs := by
    induction qs with
    | nil => exact List.Forall₂.nil
    | cons u rest ih => exact List.Forall₂.cons ⟨rfl,List.filter_sublist.subset⟩ ih
  exact maps ts

theorem close_below (ts : Tables) : Below (close ts) ts := by
  have descends (fuel : Nat) : Below ((advance^[fuel]) ts) ts := by
    induction fuel with
    | zero => exact below_refl ts
    | succ k ih => rw [Function.iterate_succ_apply']; exact below_trans (advance_below _) ih
  exact descends _

theorem close_greatest {ts fixed : Tables} (stable : advance fixed = fixed) :
    Below fixed (close ts) ↔ Below fixed ts := by
  refine ⟨fun h => below_trans h (close_below ts),fun below => ?_⟩
  have kept (n : Nat) : Below fixed ((advance^[n]) ts) := by
    induction n with
    | zero => exact below
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact stable ▸ advance_mono ih
  exact kept _

theorem rejects_overlap {ts : Tables} (hit : ScopePairLift.reject ts = true) : reject ts = true := by
  let start := ScopePairLift.lift ts
  let final := close start
  have smaller : Below final (ScopeConsistency.close start) :=
    (ScopeConsistency.close_greatest (overlap_of_fixed (close_fixed start))).mpr (close_below start)
  obtain ⟨u,hu,empty⟩ := List.any_eq_true.mp hit
  obtain ⟨t,ht,_,sub⟩ := ScopeConsistency.aligned_left smaller hu
  have nil : u.2 = [] := List.isEmpty_iff.mp empty
  have nothing : t.2 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun w hw => by
    have kept := sub hw
    simp [nil] at kept)
  exact List.any_eq_true.mpr ⟨t,ht,by simp [nothing]⟩

private theorem empty_advance {ts : Tables} (hit : emptyTable ts = true) : emptyTable (advance ts) = true := by
  obtain ⟨t,found,none⟩ := List.any_eq_true.mp hit
  have nil : t.2 = [] := List.isEmpty_iff.mp none
  exact List.any_eq_true.mpr ⟨retain ts t,List.mem_map_of_mem found,by simp [retain,trimWith,nil]⟩

theorem empty_close_of_prefix {ts : Tables} {n : Nat} (within : n ≤ mass ts)
    (hit : emptyTable ((advance^[n]) ts) = true) : emptyTable (close ts) = true := by
  obtain ⟨m,count⟩ := Nat.exists_eq_add_of_le' within
  rw [close,count,Function.iterate_add_apply]
  clear count within
  induction m with
  | zero => exact hit
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact empty_advance ih

abbrev State := Bool × Tables

def tick (s : State) : State :=
  if s.1 then s else
    let next := advance s.2
    (next == s.2,next)

private theorem tick_marks_fixed (s : State) (valid : s.1 = true → advance s.2 = s.2) :
    (tick s).1 = true → advance (tick s).2 = (tick s).2 := by
  cases done : s.1
  · simpa only [tick,done,Bool.false_eq_true,ite_false,beq_iff_eq] using
      (fun same : advance s.2 = s.2 => congrArg advance same)
  · simpa only [tick,done,ite_true] using valid

private theorem tick_eq_advance (s : State) (valid : s.1 = true → advance s.2 = s.2) :
    (tick s).2 = advance s.2 := by
  cases done : s.1 <;> simp [tick,done,valid]

def closeEarly (ts : Tables) : Tables := ((tick^[mass ts]) (false,ts)).2

theorem closeEarly_exact (ts : Tables) : closeEarly ts = close ts := by
  have loops (n : Nat) (s : State) (valid : s.1 = true → advance s.2 = s.2) :
      ((tick^[n]) s).2 = (advance^[n]) s.2 := by
    induction n generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
        ih (tick s) (tick_marks_fixed s valid),tick_eq_advance s valid]
  exact loops _ _ (by simp)

def rejectEarly (ts : Tables) : Bool := emptyTable (closeEarly (ScopePairLift.lift ts))

theorem rejectEarly_exact (ts : Tables) : rejectEarly ts = reject ts := by
  rw [rejectEarly,reject,closeEarly_exact]

end CanonicalResidual.ScopeAffineFeedback
