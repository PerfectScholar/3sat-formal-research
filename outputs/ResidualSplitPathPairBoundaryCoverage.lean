import ResidualSplitPathPairBoundary

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed hop seed_catalogued seed_hit catalogue_closed)
open PhaseJoin.Cofactor.Blocks (Closed mem_active)

def ApartByPair (f : CNF Nat) (scope : Names) (u v : Nat) : Prop :=
  ∀ r ∈ localRows f scope, ∀ l ∈ r, l.1 ∉ scope →
    ∃ s ∈ f, u ∈ s.map Prod.fst ∧ v ∈ s.map Prod.fst ∧ l.1 ∈ s.map Prod.fst

theorem excluded_third {f : CNF Nat} {scope : Names} {u v w : Nat}
    (width : BinaryBody f scope) (hu : u ∈ scope) (hv : v ∈ scope)
    (blocked : containsThird (index f) (u,v) w = true) : w ∉ scope := by
  obtain ⟨wu,wv,order,r,hr,ur,vr,wr⟩ := third_exact.mp blocked
  obtain ⟨l,hl,hname⟩ := List.mem_map.mp ur
  have localRow := mem_local.mpr ⟨hr,l,hl,hname.symm ▸ hu⟩
  have cap := width r localRow
  intro hw
  have retains (n : Nat) (inRow : n ∈ r.map Prod.fst) (inScope : n ∈ scope) :
      n ∈ (trim scope r).map Prod.fst := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inRow
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr inScope⟩)
  have nd : ([u,v,w] : Names).Nodup := by
    simp [Nat.ne_of_lt order,Ne.symm wu,Ne.symm wv]
  have included : ([u,v,w] : Names) ⊆ (trim scope r).map Prod.fst := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact retains _ ur hu
    · exact retains _ vr hv
    · exact retains _ wr hw
  have many := nd.length_le_of_subset included
  simp only [List.length_cons,List.length_nil,List.length_map] at many
  omega

theorem available_pair {f : CNF Nat} {u v : Nat} (order : u < v)
    {r : Clause Nat} (hr : r ∈ f) (atU : u ∈ r.map Prod.fst) (atV : v ∈ r.map Prod.fst) :
    (u,v) ∈ pairs (index f) :=
  List.mem_dedup.mpr (List.mem_map.mpr ⟨((u,v),r.map Prod.fst),
    index_exact.mpr ⟨r,hr,rfl,atU,atV,order⟩,rfl⟩)

theorem pair_region_erased {f : CNF Nat} {scope : Names} {u v : Nat}
    (order : u < v) (pairLive : (u,v) ∈ pairs (index f))
    (live : scope ⊆ f.distinctVars) (hu : u ∈ scope) (hv : v ∈ scope)
    (apart : ApartByPair f scope u v) (width : BinaryBody f scope) (model : InternalModel f scope) :
    ∀ w, Relation.ReflTransGen (hop (f,scope)) u w → w ∈ erasedNames f := by
  let keep := mask f.distinctVars (index f) (u,v)
  have allowed : scope ⊆ keep := by
    intro w hw
    apply List.mem_filter.mpr
    refine ⟨live hw,?_⟩
    have no : containsThird (index f) (u,v) w = false :=
      Bool.eq_false_of_not_eq_true fun yes => excluded_third width hu hv yes hw
    simp [no]
  have closed : Closed (f,keep) scope := by
    intro r hr l hl permitted
    by_contra off
    have wu : l.1 ≠ u := fun eq => off (eq.symm ▸ hu)
    have wv : l.1 ≠ v := fun eq => off (eq.symm ▸ hv)
    have gone := third_exact.mpr ⟨wu,wv,order,apart r hr l hl off⟩
    have accepted : (!containsThird (index f) (u,v) l.1) = true := (List.mem_filter.mp permitted).2
    rw [gone] at accepted
    contradiction
  let b := seedComponent f (index f) (u,v)
  have active : u ∈ PhaseJoin.Cofactor.Blocks.active (f,keep) :=
    mem_active.mpr ⟨live hu,allowed hu⟩
  have known := seed_catalogued active
  have present {w : Nat} (path : Relation.ReflTransGen (hop (f,scope)) u w) : w ∈ b := by
    induction path with
    | refl => exact seed_hit active
    | tail _ edge ih =>
      obtain ⟨permit,r,hr,⟨left,hl⟩,⟨right,hh⟩⟩ := edge
      exact catalogue_closed known r (mem_local.mpr ⟨hr,(_,left),hl,ih⟩)
        (_,right) hh (allowed (mem_active.mp permit).2)
  have good : passes f b = true := mask_seed_certificate live allowed closed width model hu
  have there : b ∈ regions f := List.mem_dedup.mpr (List.mem_map_of_mem pairLive)
  exact fun w hw => List.mem_flatten.mpr ⟨b,List.mem_filter.mpr ⟨there,good⟩,present hw⟩

theorem regions_count {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    (regions f).length ≤ 9 * f.length := by
  have rowBound (r : Clause Nat) (small : r.length ≤ 3) : (rowEntries r).length ≤ 9 := by
    let ns := r.map Prod.fst
    have sum (xs : Names) : (xs.flatMap fun u => (ns.filter fun v => decide (u < v)).map (u,·)).length ≤
        xs.length * ns.length := by
      induction xs with
      | nil => simp
      | cons u rest ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
        exact (Nat.add_le_add (List.length_filter_le ..) ih).trans_eq (Nat.add_comm ..)
    have bound : ns.length ≤ 3 := by simpa [ns] using small
    simpa only [rowEntries,pairsOn,List.length_map] using (sum ns).trans (Nat.mul_le_mul bound bound)
  have tableBound (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) : (index f).length ≤ 9*f.length := by
    induction f with
    | nil => simp [index]
    | cons r rs ih =>
      have rest := ih (fun c hc => width c (List.mem_cons_of_mem _ hc))
      have thisRow := rowBound r (width r List.mem_cons_self)
      simp only [index,List.flatMap_cons,List.length_append,List.length_cons] at rest ⊢
      omega
  have first : (regions f).length ≤ (pairs (index f)).length := by
    simpa only [regions,List.length_map] using
      (List.dedup_sublist ((pairs (index f)).map (seedComponent f (index f)))).length_le
  have second : (pairs (index f)).length ≤ (index f).length := by
    simpa only [pairs,List.length_map] using (List.dedup_sublist ((index f).map Prod.fst)).length_le
  exact first.trans (second.trans (tableBound f width))

theorem rejects_after_pair_erasure {name : SplitRetag.SplitName ↪ Nat}
    {source seed noise raw : CNF Nat} {scope : Names}
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (whole : raw.Perm (seed ++ noise)) (gone : scope ⊆ erasedNames raw)
    (coreSafe : ∀ r ∈ seed, ∀ l ∈ r, l.1 ∉ erasedNames raw)
    (interference : ∀ i : Nat, ∀ r, source[i]? = some r → ∀ j < r.length - 3, ∀ bit : Bool,
      ∀ s ∈ noise, (name (.inr (i,j)),bit) ∈ s → ∃ l ∈ s, l.1 ∈ scope)
    (separated : SplitRetag.Separated source)
    (refuted : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    attempt raw = some false := by
  have hit := split_rejects_after_erasing_names core whole gone coreSafe interference separated refuted
  exact attempt_of_erased_reject (BinaryAutarky.attempt_extends
    (ComponentPeel.attempt_extends (Subsumption.attempt_extends hit)))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary
