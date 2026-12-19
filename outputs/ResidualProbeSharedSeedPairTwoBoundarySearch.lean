import ResidualProbeSharedSeedPairTwoBoundaryReduction

/-! Discover bounded two-attachment regions and apply the budget-preserving replacement. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity
open Function
open Pivot (drop drop_iff)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint.Neighborhood.Crown (incident)

def profile (g : Edges) (u v : Nat) (xs : List Nat) : Costs :=
  let part := incident g xs
  let table := Pendant.alternatives 6 xs
  ⟨(Pendant.costTable part [] table).getD 0,
   (Pendant.costTable part [u] table).getD 0,
   (Pendant.costTable part [v] table).getD 0,
   (Pendant.costTable part [u,v] table).getD 0⟩

theorem profile_certified {g : Edges} {u v : Nat} {xs : List Nat}
    (nodup : xs.Nodup) (fit : xs.length ≤ 6) : Certified g u v xs (profile g u v xs) := by
  have cost_known (chosen : List Nat) :
      Pendant.LocalMin (incident g xs) chosen xs ((Pendant.cost (incident g xs) chosen xs).getD 0) := by
    obtain ⟨n,hn⟩ := Pendant.cost_exists nodup fit (Pendant.incident_all g xs chosen)
    rw [hn]
    exact Pendant.cost_exact nodup fit hn
  intro x y
  cases x <;> cases y <;> exact cost_known _

def screen (g : Edges) (u v : Nat) (xs : List Nat) : Bool :=
  decide (2 ≤ xs.length) && (decide (xs.length ≤ 6) &&
    ((u != v) && (!xs.contains u && (!xs.contains v &&
      (incident g xs).all fun e =>
        (xs.contains e.1 || e.1 == u || e.1 == v) &&
        (xs.contains e.2 || e.2 == u || e.2 == v)))))

theorem screen_exact {g : Edges} {u v : Nat} {xs : List Nat} :
    screen g u v xs = true ↔ 2 ≤ xs.length ∧ xs.length ≤ 6 ∧
      u ≠ v ∧ u ∉ xs ∧ v ∉ xs ∧ ∀ e ∈ incident g xs,
        (e.1 ∈ xs ∨ e.1 = u ∨ e.1 = v) ∧ (e.2 ∈ xs ∨ e.2 = u ∨ e.2 = v) := by
  simp [screen,List.all_eq_true,Bool.and_eq_true,or_assoc]

private theorem link_names {m : Mode} {u v w : Nat} {e : Nat × Nat} (h : e ∈ links m u v w) :
    (e.1 = u ∨ e.1 = v ∨ (m = .common ∧ e.1 = w)) ∧
      (e.2 = u ∨ e.2 = v ∨ (m = .common ∧ e.2 = w)) := by
  cases m <;> simp [links] at h
  all_goals rcases h with rfl | rfl <;> simp

private def released (t : Costs) (xs : List Nat) (w : Nat) : Finset Nat :=
  if mode t = .common then xs.toFinset.erase w else xs.toFinset

private theorem released_sub (t : Costs) (xs : List Nat) (w : Nat) :
    released t xs w ⊆ xs.toFinset := by
  unfold released
  split
  · exact Finset.erase_subset _ _
  · exact fun _ h => h

private theorem replace_scope {g : Edges} {u v w : Nat} {xs : List Nat} (t : Costs)
    (sep : Boundary g u v xs) (hw : w ∈ xs) :
    (vertices (replace g u v w xs t)).toFinset ⊆ (vertices g).toFinset \ released t xs w := by
  intro x hx
  obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hx)
  rcases List.mem_append.mp he with old | new
  · obtain ⟨before,a,b⟩ := drop_iff.mp old
    have absent : x ∉ xs := side.elim (fun eq => eq.symm ▸ a) (fun eq => eq.symm ▸ b)
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,before,side⟩),
      fun h => absent (List.mem_toFinset.mp (released_sub _ _ _ h))⟩
  · have named := side.elim (fun eq => eq.symm ▸ (link_names new).1) (fun eq => eq.symm ▸ (link_names new).2)
    rcases named with rfl | rfl | ⟨common,rfl⟩
    · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr sep.leftAlive,
        fun h => sep.leftOutside (List.mem_toFinset.mp (released_sub _ _ _ h))⟩
    · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr sep.rightAlive,
        fun h => sep.rightOutside (List.mem_toFinset.mp (released_sub _ _ _ h))⟩
    · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (sep.inside hw),by simp [released,common]⟩

private theorem erased_count {xs : List Nat} {w : Nat} (nodup : xs.Nodup) (hw : w ∈ xs) :
    (xs.toFinset.erase w).card+1 = xs.length :=
  (Finset.card_erase_add_one (List.mem_toFinset.mpr hw)).trans (List.toFinset_card_of_nodup nodup)

private theorem released_room {g : Edges} {u v w : Nat} {xs : List Nat} (t : Costs)
    (sep : Boundary g u v xs) (hw : w ∈ xs) :
    (vertices (replace g u v w xs t)).length+(released t xs w).card ≤ (vertices g).length := by
  have take := Finset.card_le_card (replace_scope t sep hw)
  have within : released t xs w ⊆ (vertices g).toFinset := fun _ h =>
    List.mem_toFinset.mpr (sep.inside (List.mem_toFinset.mp (released_sub _ _ _ h)))
  have split := Finset.card_sdiff_add_card_inter (vertices g).toFinset (released t xs w)
  rw [Finset.inter_eq_right.mpr within] at split
  have vc (a : Edges) : (vertices a).toFinset.card = (vertices a).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [vc] at take split
  omega

theorem replace_smaller {g : Edges} {u v w : Nat} {xs : List Nat} (t : Costs)
    (sep : Boundary g u v xs) (hw : w ∈ xs) (size : 2 ≤ xs.length) :
    (vertices (replace g u v w xs t)).length < (vertices g).length := by
  have room := released_room t sep hw
  have lower : 0 < (released t xs w).card := by
    by_cases h : mode t = .common
    · rw [released,ite_eq_left h]
      have eq := erased_count sep.unique hw
      omega
    · rw [released,ite_eq_right h,List.toFinset_card_of_nodup sep.unique]
      omega
  omega

private theorem common_paid {t : Costs} (ordered : t.Monotone) (common : mode t = .common) :
    t.both+1 ≤ t.neither := by
  obtain ⟨_,_,left,_⟩ := ordered
  unfold mode at common
  split at common
  · split at common
    · split at common <;> cases common
    · cases common
  · split at common
    · cases common
    · omega

theorem replace_charge {g : Edges} {u v w : Nat} {xs : List Nat} {t : Costs}
    (sep : Boundary g u v xs) (hw : w ∈ xs) (ok : Certified g u v xs t) :
    (vertices (replace g u v w xs t)).length+t.both ≤ (vertices g).length := by
  have count : t.both ≤ (released t xs w).card := by
    by_cases h : mode t = .common
    · have gap := common_paid (certified_monotone ok) h
      have limit := Pendant.incident_cost_bound sep.unique (ok false false)
      change t.neither ≤ xs.length at limit
      rw [released,ite_eq_left h]
      have size := erased_count sep.unique hw
      omega
    · rw [released,ite_eq_right h,List.toFinset_card_of_nodup sep.unique]
      exact Pendant.incident_cost_bound sep.unique (ok true true)
  exact (Nat.add_le_add_left count _).trans (released_room t sep hw)

theorem replace_names {g : Edges} {u v w : Nat} {xs : List Nat} (t : Costs)
    (sep : Boundary g u v xs) (hw : w ∈ xs) :
    vertices (replace g u v w xs t) ⊆ vertices g :=
  fun _ h => List.mem_toFinset.mp (Finset.mem_sdiff.mp
    (replace_scope t sep hw (List.mem_toFinset.mpr h))).1

theorem replace_rows (g : Edges) (u v w : Nat) (xs : List Nat) (t : Costs) :
    (replace g u v w xs t).length ≤ g.length+2 := by
  have a : (drop g xs).length ≤ g.length := List.length_filter_le _ _
  have b : (links (mode t) u v w).length ≤ 2 := by
    cases mode t <;> simp [links]
  rw [replace,List.length_append]
  exact Nat.add_le_add a b

structure Result (g : Edges) (p : Packet) : Prop where
  smaller : (vertices p.1).length < (vertices g).length
  names : vertices p.1 ⊆ vertices g
  rows : p.1.length ≤ g.length+2
  charge : (vertices p.1).length+p.2 ≤ (vertices g).length
  exact : ∀ k, DoubleCover.Tie.FixedPoint.within (g,k) ↔
    p.2 ≤ k ∧ DoubleCover.Tie.FixedPoint.within (p.1,k-p.2)

def rewrite (g : Edges) (u v : Nat) (xs : List Nat) : Packet :=
  let t := profile g u v xs
  (replace g u v (xs.headD 0) xs t,t.both)

def offer (g : Edges) (u v : Nat) (xs : List Nat) : Option Packet :=
  if screen g u v xs then some (rewrite g u v xs) else none

theorem offer_result {g : Edges} {u v : Nat} {xs : List Nat} {p : Packet}
    (hu : u ∈ vertices g) (hv : v ∈ vertices g) (inside : xs ⊆ vertices g) (nodup : xs.Nodup)
    (found : offer g u v xs = some p) : Result g p := by
  by_cases hs : screen g u v xs = true
  · have eq : rewrite g u v xs = p := by simpa [offer,hs] using found
    subst p
    obtain ⟨lower,fit,distinct,outsideU,outsideV,scope⟩ := screen_exact.mp hs
    let t := profile g u v xs
    have sep : Boundary g u v xs := ⟨distinct,hu,hv,outsideU,outsideV,inside,nodup,scope⟩
    have head : xs.headD 0 ∈ xs := by
      cases xs with
      | nil => simp at lower
      | cons x xs => simp
    have cert := profile_certified (g := g) (u := u) (v := v) nodup fit
    exact ⟨replace_smaller t sep head lower,replace_names t sep head,replace_rows g u v _ xs t,
      replace_charge sep head cert,budget_exact sep head cert⟩
  · simp [offer,hs] at found

abbrev Candidate := (Nat × Nat) × Nat

def grow (g : Edges) (u v : Nat) (xs : List Nat) : List Nat :=
  (Pendant.grow g u xs).filter (· != v)

def region (g : Edges) (q : Candidate) : List Nat :=
  (grow g q.1.1 q.2)^[5] [q.1.2]

theorem region_inside (g : Edges) (q : Candidate) : region g q ⊆ vertices g := by
  unfold region
  rw [show (5 : Nat) = 4+1 from rfl,iterate_succ_apply']
  exact fun _ hx => (Pendant.grow_exact.mp (List.mem_filter.mp hx).1).1

theorem region_nodup (g : Edges) (q : Candidate) : (region g q).Nodup := by
  unfold region
  rw [show (5 : Nat) = 4+1 from rfl,iterate_succ_apply']
  exact ((List.nodup_dedup _).filter _).filter _

def candidates (g : Edges) : List Candidate :=
  let names := vertices g
  (Pendant.oriented g).flatMap fun e => names.map (e, ·)

def probe (g : Edges) (q : Candidate) : Option Packet :=
  offer g q.1.1 q.2 (region g q)

def pick (g : Edges) : Option Candidate :=
  (candidates g).find? fun q => (probe g q).isSome

def extra (g : Edges) : Option Packet := (pick g).elim none (probe g)

theorem extra_result {g : Edges} {p : Packet} (found : extra g = some p) : Result g p := by
  cases hk : pick g with
  | none => simp [extra,hk] at found
  | some q =>
    have foundCandidate : q ∈ candidates g := List.mem_of_find?_eq_some hk
    obtain ⟨e,he,row⟩ := List.mem_flatMap.mp foundCandidate
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp row
    have hu : e.1 ∈ vertices g := (Pendant.oriented_exact.mp he).elim
      (fun h => vertices_iff.mpr ⟨e,h,.inl rfl⟩) (fun h => vertices_iff.mpr ⟨e.swap,h,.inr rfl⟩)
    exact offer_result hu hv (region_inside ..) (region_nodup ..) (by simpa [extra,hk,probe] using found)

def applyPacket (q : Edges × Nat) (p : Packet) : Option (Edges × Nat) :=
  if p.2 ≤ q.2 then some (p.1,q.2-p.2) else none

def compact (q : Edges × Nat) : Option (Edges × Nat) :=
  (extra q.1).elim (some q) (applyPacket q)

theorem compact_exact (q : Edges × Nat) :
    DoubleCover.Tie.FixedPoint.within q ↔
      ∃ p,compact q = some p ∧ DoubleCover.Tie.FixedPoint.within p := by
  cases h : extra q.1 with
  | none => simp [compact,h]
  | some p =>
    have proof := (extra_result h).exact q.2
    change DoubleCover.Tie.FixedPoint.within (q.1,q.2) ↔ _
    rw [proof]
    by_cases budget : p.2 ≤ q.2
    · simp [compact,h,applyPacket,budget]
    · simp [compact,h,applyPacket,budget]

def preprocess (q : Edges × Nat) : Option (Edges × Nat) :=
  (compact q).elim none Pendant.compact

theorem preprocess_exact (q : Edges × Nat) :
    DoubleCover.Tie.FixedPoint.within q ↔
      ∃ p,preprocess q = some p ∧ DoubleCover.Tie.FixedPoint.within p := by
  rw [compact_exact]
  cases h : compact q with
  | none => simp [preprocess,h]
  | some p => simpa [preprocess,h] using Pendant.compact_exact p

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary
