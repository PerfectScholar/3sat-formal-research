import ResidualNAEQuadraticCliqueSymmetricPairExceptionPacking

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open RootDebit (symmetricBias)

set_option maxHeartbeats 1400000

def bounded (es : List Coupling) : Nat → List Key → Option (List Key)
  | 0, xs => if (obstruction es xs).isSome then none else some []
  | k+1, xs =>
    (obstruction es xs).elim (some []) (fun bs =>
      bs.findSome? (fun p => (bounded es k (xs.erase p)).map (p::·)))

private theorem remain_empty (xs : List Key) : remain xs [] = xs := by
  simp [remain]

private theorem remain_erase {xs : List Key} (nd : xs.Nodup) (p : Key) (gone : List Key) :
    remain (xs.erase p) gone = remain xs (p::gone) := by
  unfold remain
  rw [nd.erase_eq_filter,List.filter_filter]
  apply List.filter_congr
  intro q _
  by_cases h : q = p <;> simp [h]

private theorem remain_perm (xs : List Key) {ds cs : List Key} (perm : ds.Perm cs) :
    remain xs ds = remain xs cs := by
  unfold remain
  apply List.filter_congr
  intro x _
  exact congrArg Bool.not (Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using perm.mem_iff))

theorem bounded_sound {es : List Coupling} {xs picked : List Key} {k : Nat}
    (sym : symmetricBias es xs = true) (nd : xs.Nodup) (h : bounded es k xs = some picked) :
    picked.Nodup ∧ picked ⊆ xs ∧ picked.length ≤ k ∧ Stable es (remain xs picked) := by
  induction k generalizing xs picked with
  | zero =>
    cases obs : obstruction es xs with
    | none =>
      have eq : [] = picked := Option.some.inj (by simpa [bounded,obs] using h : some [] = some picked)
      subst picked
      exact ⟨by simp,by simp,le_rfl,by rw [remain_empty]; exact no_obstruction_stable sym obs⟩
    | some b => simp [bounded,obs] at h
  | succ k ih =>
    cases obs : obstruction es xs with
    | none =>
      have eq : [] = picked := Option.some.inj (by simpa [bounded,obs] using h : some [] = some picked)
      subst picked
      exact ⟨by simp,by simp,by simp,by rw [remain_empty]; exact no_obstruction_stable sym obs⟩
    | some b =>
      simp only [bounded,obs,Option.elim_some] at h
      obtain ⟨_,p,_,decomp,found,_⟩ := List.findSome?_eq_some_iff.mp h
      have belong : p ∈ b := by rw [decomp]; exact List.mem_append_right _ List.mem_cons_self
      have parent := (obstruction_sound obs).1 belong
      cases search : bounded es k (xs.erase p) with
      | none => simp [search] at found
      | some tail =>
        have eq : p::tail = picked := Option.some.inj (by simpa only [search,Option.map_some] using found)
        subst picked
        have restSym : symmetricBias es (xs.erase p) = true := symmetric_sub sym List.erase_subset
        have ⟨distinct,sub,size,good⟩ := ih restSym (nd.erase _) search
        refine ⟨List.nodup_cons.mpr ⟨fun hp => nd.not_mem_erase (sub hp),distinct⟩,?_,?_,?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | later
          · exact parent
          · exact List.erase_subset (sub later)
        · exact Nat.add_le_add_right size 1
        · rwa [← remain_erase nd]

private theorem block_hit {es : List Coupling} {xs ds b : List Key}
    (obs : obstruction es xs = some b) (good : Stable es (remain xs ds)) : ∃ p ∈ b, p ∈ ds := by
  obtain ⟨sub,bad⟩ := obstruction_sound obs
  by_contra none
  exact bad.persists _
    (fun p hp => remain_mem.mpr ⟨sub hp,fun hp' => none ⟨p,hp,hp'⟩⟩) good

theorem bounded_complete {es : List Coupling} {xs ds : List Key} {k : Nat}
    (sym : symmetricBias es xs = true) (nd : xs.Nodup)
    (size : ds.length ≤ k) (good : Stable es (remain xs ds)) :
    ∃ out, bounded es k xs = some out := by
  induction k generalizing xs ds with
  | zero =>
    have empty : ds = [] := List.length_eq_zero_iff.mp (by omega)
    subst ds
    rw [remain_empty] at good
    exact ⟨[],by simp [bounded,(obstruction_complete sym).mpr good]⟩
  | succ k ih =>
    cases obs : obstruction es xs with
    | none => exact ⟨[],by simp [bounded,obs]⟩
    | some b =>
      obtain ⟨p,hb,hd⟩ := block_hit obs good
      have sub : xs.erase p ⊆ xs := List.erase_subset
      have plen := (List.perm_cons_erase hd).length_eq
      have restSize : (ds.erase p).length ≤ k := by
        simp only [List.length_cons] at plen
        omega
      have newGood : Stable es (remain (xs.erase p) (ds.erase p)) := by
        rw [remain_erase nd,← remain_perm xs (List.perm_cons_erase hd)]
        exact good
      obtain ⟨out,yes⟩ := ih (symmetric_sub sym sub) (nd.erase _) restSize newGood
      unfold bounded
      rw [obs,Option.elim_some]
      cases search : b.findSome? (fun q => (bounded es k (xs.erase q)).map (q::·)) with
      | none =>
        have no := List.findSome?_eq_none_iff.mp search p hb
        simp [yes] at no
      | some got => exact ⟨got,rfl⟩

theorem bounded_exists_iff {es : List Coupling} {xs : List Key} {k : Nat}
    (sym : symmetricBias es xs = true) (nd : xs.Nodup) :
    (∃ out, bounded es k xs = some out) ↔ ∃ ds, ds.length ≤ k ∧ Stable es (remain xs ds) := by
  constructor
  · rintro ⟨out,h⟩
    have yes := bounded_sound sym nd h
    exact ⟨out,yes.2.2.1,yes.2.2.2⟩
  · rintro ⟨ds,sz,stable⟩
    exact bounded_complete sym nd sz stable

def potential (es : List Coupling) : Nat → List Key → Nat
  | 0, _ => 1
  | k+1, xs => 1 + (obstruction es xs).elim 0
      (fun bs => (bs.map (fun p => potential es k (xs.erase p))).sum)

def nodes : Nat → Nat
  | 0 => 1
  | k+1 => 1+6*nodes k

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ p ∈ xs, f p ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    have head := h p List.mem_cons_self
    have rest := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    omega

theorem potential_bound (es : List Coupling) (xs : List Key) (k : Nat) :
    potential es k xs ≤ nodes k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases obs : obstruction es xs with
    | none => simp [potential,nodes,obs]
    | some bs =>
      have size := (obstruction_sound obs).2.size
      simp only [potential,obs,Option.elim_some,nodes]
      exact Nat.add_le_add_left ((sum_bound bs _ (nodes k) (fun p _ => ih (xs.erase p))).trans
        (Nat.mul_le_mul_right _ size)) 1

theorem nodes_closed (k : Nat) : 5*nodes k+1 = 6^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nodes,pow_succ,← ih]
    omega

#print axioms bounded_sound
#print axioms bounded_complete
#print axioms bounded_exists_iff
#print axioms potential_bound
#print axioms nodes_closed

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
