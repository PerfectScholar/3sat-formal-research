import ResidualColourBalancedPort

namespace CanonicalResidual.ColourApexFold.BalancedPort

open TwoPortProjection (interior exterior rewrite)
open TwoPortProjection.Discovery (Cut Region frame component mem_available mem_component)
open TilePartialScan (parts)

def Admissible (source g : Graph) : Prop :=
  g.1.Nodup ∧ PairQuotient.ScopedEdges g ∧ g.1 ⊆ source.1

theorem prepare_admissible (g : Graph) : Admissible g (CutFactor.prepare g) :=
  ⟨List.nodup_dedup _,OnePortPeel.induced_scope _ _,fun _ h => List.mem_dedup.mp h⟩

def root (g : Graph) : Graph := PairQuotient.normalize (CutFactor.prepare g)

theorem root_exact (g : Graph) : Colourable (root g) 3 ↔ Colourable g 3 :=
  (PairQuotient.normalize_exact _ 3).trans (CutFactor.prepare_exact g)

theorem root_admissible (g : Graph) : Admissible g (root g) :=
  ⟨(prepare_admissible g).1,PairQuotient.normalize_scoped _,(prepare_admissible g).2.2⟩


theorem region_admissible {src g : Graph} {cut : Region} (within : Admissible src g)
    (valid : Valid g cut) (same : Bool) : Admissible src (regionGraph g cut same) := by
  have closed := valid.1
  have nd : (interior g cut.1 cut.2).1.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨closed.secondaryOutside,valid.2.1⟩⟩
    simp only [List.mem_cons,not_or]
    exact ⟨closed.distinct,closed.primaryOutside⟩
  have held : (interior g cut.1 cut.2).1 ⊆ src.1 := by
    intro v used
    rcases TwoPortProjection.interior_member.mp used with rfl | rfl | away
    · exact within.2.2 closed.primary
    · exact within.2.2 closed.secondary
    · exact within.2.2 (closed.contained away)
  cases same
  · exact ⟨nd,PairQuotient.normalize_scoped _,held⟩
  · exact ⟨nd.filter (fun v => v != cut.1.2),PairQuotient.normalize_scoped _,
      fun _ used => held (List.mem_filter.mp used).1⟩

theorem remainder_admissible {src g t : Graph} {cut : Region} {same diff : Bool}
    (within : Admissible src g) (found : rewrite g cut.1 cut.2 same diff = some t) :
    Admissible src t := by
  let o := exterior g cut.2
  have nd : o.1.Nodup := within.1.filter _
  have sub : o.1 ⊆ src.1 := fun _ used => within.2.2 (TwoPortProjection.exterior_member.mp used).1
  cases same <;> cases diff <;> simp [rewrite] at found
  · subst t
    exact ⟨nd,PairQuotient.normalize_scoped _,sub⟩
  · subst t
    exact ⟨nd.filter (fun v => v != cut.1.2),PairQuotient.normalize_scoped _,fun _ used => sub (List.mem_filter.mp used).1⟩
  · subst t
    exact ⟨nd,PairQuotient.normalize_scoped _,sub⟩

private theorem frame_size {g : Graph} {e : Edge} (unique : g.1.Nodup)
    (first : e.1 ∈ g.1) (last : e.2 ∈ g.1) (apart : e.1 ≠ e.2) :
    (frame (g,e)).1.length = g.1.length-2 := by
  let removed (v : Nat) := (v == e.1) || (v == e.2)
  have lost : (g.1.filter removed).length = 2 := by
    have nodup := unique.filter removed
    have eq : (g.1.filter removed).toFinset = {e.1,e.2} := by
      ext u
      simp only [List.mem_toFinset,List.mem_filter,removed,Bool.or_eq_true_iff,beq_iff_eq,
        Finset.mem_insert,Finset.mem_singleton]
      exact ⟨And.right,fun h => ⟨h.elim (fun eq => eq.symm ▸ first) (fun eq => eq.symm ▸ last),h⟩⟩
    have h := congrArg Finset.card eq
    rwa [List.toFinset_card_of_nodup nodup,Finset.card_insert_of_notMem (by simpa using apart),
      Finset.card_singleton] at h
  have keep : (frame (g,e)).1 = g.1.filter (fun v => !removed v) := by
    change (g.1.dedup.filter (fun v => v != e.1 && v != e.2)) = _
    rw [unique.dedup]
    apply List.filter_congr
    intro v _
    change (!(v == e.1) && !(v == e.2)) = !((v == e.1) || (v == e.2))
    cases (v == e.1) <;> cases (v == e.2) <;> rfl
  have sum : g.1.length = (g.1.filter removed).length + (g.1.filter (fun v => !removed v)).length := by
    simpa [List.countP_eq_length_filter] using List.length_eq_countP_add_countP removed (l := g.1)
  rw [keep,lost] at *
  omega

private theorem locate_member {g : Graph} {cut : Region} (hit : locate g = some cut) :
    cut.2 ∈ parts (frame (g,cut.1)) := by
  obtain ⟨e,_,found⟩ := List.exists_of_findSome?_eq_some hit
  change atPair (g,e) = some cut at found
  obtain ⟨r,listed,offerHit⟩ := List.exists_of_findSome?_eq_some found
  unfold offer at offerHit
  split at offerHit
  · have same : (e,r) = cut := Option.some.inj offerHit
    subst cut
    exact listed
  · contradiction

def NoPairSplit (g : Graph) : Prop :=
  ∀ e : Edge, e.1 ∈ g.1 → e.2 ∈ g.1 → e.1 ≠ e.2 →
    ∀ a ∈ parts (frame (g,e)),∀ b ∈ parts (frame (g,e)),a = b

theorem terminal_no_pair_split {g : Graph} (terminal : locate g = none) : NoPairSplit g := by
  intro e first last apart a ha b hb
  by_contra h
  exact locate_of_two_parts first last apart ha hb h terminal

theorem no_pair_split_terminal {g : Graph} (unique : g.1.Nodup) (unsplit : NoPairSplit g) : locate g = none := by
  cases hit : locate g with
  | none => rfl
  | some cut =>
    have valid := locate_valid hit
    have body := locate_member hit
    have closed := valid.1
    have all : (frame (g,cut.1)).1 ⊆ cut.2 := by
      intro v live
      have used := TilePartialScan.component_listed live
      have same := unsplit cut.1 closed.primary closed.secondary closed.distinct _ used _ body
      exact same ▸ mem_component.mpr ⟨live,.refl⟩
    have nd : (frame (g,cut.1)).1.Nodup := (List.nodup_dedup _).filter _
    have less : (frame (g,cut.1)).1.length ≤ cut.2.length := nd.length_le_of_subset all
    rw [frame_size unique closed.primary closed.secondary closed.distinct] at less
    have nonempty : 0 < cut.2.length := List.length_pos_iff.mpr valid.2.2.1
    have half := valid.2.2.2
    omega

theorem terminal_iff_no_pair_split {g : Graph} (unique : g.1.Nodup) :
    locate g = none ↔ NoPairSplit g :=
  ⟨terminal_no_pair_split,no_pair_split_terminal unique⟩

end CanonicalResidual.ColourApexFold.BalancedPort
