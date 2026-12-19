import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open Gram (Vector Weight)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def rank (rs : TallyRows) : Nat := (rs.map fun r=>r.1.length+1).sum

theorem project_sizes (s : TallyState) (r : TallyRow) (cap : Nat) :
    (projected cap s r).1.length+(hiddenNames s r).length=r.1.length := by
  have perm : (TallyProject.publicPart (outside s r) r.1++TallyProject.hidden (outside s r) r.1).Perm r.1 :=
    List.filter_append_perm _ _
  simpa [projected,TallyProject.project,hiddenNames,rowNames,TallyProject.names] using perm.length_eq

theorem project_rank (cap : Nat) (s : TallyState) :
    rank (projectAll cap s).2+(s.2.map fun r=>(hiddenNames s r).length).sum=rank s.2 := by
  unfold rank projectAll
  simp only [List.map_map,Function.comp_def]
  rw [←List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro r _
  have h := project_sizes s r cap
  omega

theorem normalize_length (r : TallyRow) : (normalize r).1.length=r.1.length := by
  have eq := (TallyProject.direction_names r.1).length_eq
  simpa [normalize,TallyProject.names] using eq

theorem normalize_rank (rs : TallyRows) : rank (rs.map normalize)=rank rs := by
  simp only [rank,List.map_map,Function.comp_def,normalize_length]

theorem fuse_rank (rs : TallyRows) : rank (Direction.fuse rs)≤rank rs := by
  have sub := (List.dedup_sublist (rs.map Prod.fst)).map (fun v : Vector=>v.length+1)
  have le := List.Sublist.sum_le_sum sub (fun _ _=>Nat.zero_le _)
  simpa [rank,Direction.fuse,Direction.keys,List.map_map,Function.comp_def] using le

theorem trim_row_rank (cap : Nat) (r : TallyRow) : rank (trimRow cap r)≤r.1.length+1 := by
  simp only [trimRow]
  split
  · simp [rank]
  · split <;> simp [rank]

theorem trim_all_rank (cap : Nat) (rs : TallyRows) : rank (trimAll cap rs)≤rank rs := by
  induction rs with
  | nil => simp [trimAll,rank]
  | cons r rs ih =>
    have row := trim_row_rank cap r
    have eq : rank (trimAll cap (r::rs))=rank (trimRow cap r)+rank (trimAll cap rs) := by
      simp [trimAll,rank]
    rw [eq]
    change _≤r.1.length+1+rank rs
    omega

theorem step_rank (cap : Nat) (s : TallyState) :
    rank (step cap s).2+(s.2.map fun r=>(hiddenNames s r).length).sum≤rank s.2 := by
  have a := trim_all_rank cap (normalizeAll (projectAll cap s).2)
  have b := fuse_rank ((projectAll cap s).2.map normalize)
  rw [normalize_rank] at b
  have p := project_rank cap s
  change rank (trimAll cap (normalizeAll (projectAll cap s).2)) + _ ≤ _
  unfold normalizeAll at a ⊢
  omega

theorem private_decreases (cap : Nat) (s : TallyState) (r : TallyRow) (rm : r∈s.2)
    (live : hiddenNames s r≠[]) : rank (step cap s).2<rank s.2 := by
  have positive := List.length_pos_of_ne_nil live
  have upper : (hiddenNames s r).length≤(s.2.map fun q=>(hiddenNames s q).length).sum :=
    List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem rm)
  have all := step_rank cap s
  omega

def tick (cap : Nat) (s : TallyState) : TallyState :=
  let out := step cap s
  if rank out.2<rank s.2 then out else s

theorem tick_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (tick cap s) := by
  simp only [tick]
  split
  · exact step_valid cap s valid
  · exact valid

theorem tick_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models (tick cap s) a)↔∃ a,Direction.Models s a := by
  simp only [tick]
  split
  · exact step_exact cap s valid
  · rfl

theorem tick_progress (cap : Nat) (s : TallyState) (changed : tick cap s≠s) :
    rank (tick cap s).2<rank s.2 := by
  by_cases strict : rank (step cap s).2<rank s.2
  · simp [tick,strict]
  · simp [tick,strict] at changed

theorem fixed_after (cap n : Nat) (s : TallyState) (room : rank s.2<n) :
    tick cap ((tick cap)^[n] s)=(tick cap)^[n] s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases fixed : tick cap s=s
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · have drop := tick_progress cap s fixed
      rw [Function.iterate_succ_apply]
      exact ih (tick cap s) (by omega)

theorem iterate_valid (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    ValidState cap ((tick cap)^[n] s) := by
  induction n with
  | zero => exact valid
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact tick_valid _ _ ih

theorem iterate_exact (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models ((tick cap)^[n] s) a)↔∃ a,Direction.Models s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_exact _ _ (iterate_valid cap n s valid)).trans ih

def close (cap : Nat) (s : TallyState) : TallyState := (tick cap)^[rank s.2+1] s

theorem close_fixed (cap : Nat) (s : TallyState) : tick cap (close cap s)=close cap s :=
  fixed_after cap _ s (by omega)

theorem close_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models (close cap s) a)↔∃ a,Direction.Models s a := iterate_exact cap _ s valid

theorem close_private_free (cap : Nat) (s : TallyState) (r : TallyRow) (rm : r∈(close cap s).2) :
    hiddenNames (close cap s) r=[] := by
  by_contra live
  have strict := private_decreases cap (close cap s) r rm live
  have fixed := close_fixed cap s
  unfold tick at fixed
  simp only [ite_eq_left strict] at fixed
  rw [fixed] at strict
  exact (Nat.lt_irrefl _ strict)

#print axioms project_rank
#print axioms step_rank
#print axioms fixed_after
#print axioms close_exact
#print axioms close_private_free

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure
