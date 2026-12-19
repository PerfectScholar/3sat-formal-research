import ResidualChainResourceTicketQuotientBarrierNative
import ResidualReciprocalAutarkyRestriction

/-! The reciprocal autarky closure discards the entire artificial prefix of the ticket barrier. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.AutarkyRecovery

open Cslib.Logic.PL
open ReciprocalAutarky (domain bad bad_mem Needs mem_domain marked_exact)

set_option maxHeartbeats 750000

private def prefixRows (cap : Nat) (f : CNF Nat) : CNF Nat :=
  [Barrier.positive,Barrier.negative] ++ Barrier.padding cap ++ Barrier.bridges cap f

private def banner (cap : Nat) (f : CNF Nat) : CNF Nat :=
  (prefixRows cap f).map (residualRow (Barrier.pad cap f))

private def translated (cap : Nat) (f : CNF Nat) : CNF Nat :=
  (f.relabel (fun v => v+(cap+3))).map (residualRow (Barrier.pad cap f))

def payload (cap : Nat) (f : CNF Nat) : CNF Nat := (translated cap f).dedup

attribute [local irreducible] sourceMap prepare

private abbrev mark (cap : Nat) (f : CNF Nat) (l : Literal Nat) : Literal Nat :=
  SignedPropagationSubstitution.rename (sourceMap (Barrier.pad cap f)) l

private theorem mark_mem {cap : Nat} {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hl : l ∈ r) :
    mark cap f l ∈ residualRow (Barrier.pad cap f) r :=
  List.mem_map_of_mem (List.mem_reverse.mpr hl)

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem prefix_pays {cap : Nat} {f : CNF Nat} {r : Clause Nat} (hr : r ∈ prefixRows cap f) :
    (∃ b, (0,b) ∈ r) ∧ ((0,true) ∈ r ∨ (1,false) ∈ r) := by
  rcases List.mem_append.mp hr with early | joining
  · rcases List.mem_append.mp early with markers | filling
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at markers
      rcases markers with rfl | rfl
      · exact ⟨⟨true,by simp [Barrier.positive]⟩,.inl (by simp [Barrier.positive])⟩
      · exact ⟨⟨false,by simp [Barrier.negative,Barrier.positive,Barrier.flip]⟩,
          .inr (by simp [Barrier.negative,Barrier.positive,Barrier.flip])⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp filling
      exact ⟨⟨true,by simp⟩,.inl (by simp)⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp joining
    exact ⟨⟨true,by simp⟩,.inl (by simp)⟩

private theorem banner_pays {cap : Nat} {f : CNF Nat} {r : Clause Nat} (hr : r ∈ banner cap f) :
    (∃ l ∈ r,l.1 = (mark cap f (0,true)).1) ∧ (mark cap f (0,true) ∈ r ∨ mark cap f (1,false) ∈ r) := by
  obtain ⟨original,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨b,hb⟩,sign⟩ := prefix_pays used
  exact ⟨⟨mark cap f (0,b),mark_mem hb,rfl⟩,sign.imp mark_mem mark_mem⟩

private theorem translated_origin {cap : Nat} {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ translated cap f) (hl : l ∈ r) :
    ∃ v ∈ f.vars, v+(cap+3) ∈ (Barrier.pad cap f).vars ∧
      l.1 = (sourceMap (Barrier.pad cap f) (v+(cap+3))).1 := by
  obtain ⟨shifted,hShift,rfl⟩ := List.mem_map.mp hr
  obtain ⟨shiftedLit,hLit,rfl⟩ := List.mem_map.mp hl
  have shiftedIn : shifted ∈ Barrier.pad cap f := List.mem_append_right _ hShift
  have member := List.mem_reverse.mp hLit
  have live := literal_live shiftedIn member
  obtain ⟨r,originalRowIn,rfl⟩ := List.mem_map.mp hShift
  obtain ⟨original,originalIn,rfl⟩ := List.mem_map.mp member
  exact ⟨original.1,literal_live originalRowIn originalIn,live,rfl⟩

private theorem banner_name_live (cap : Nat) (f : CNF Nat) {v : Nat} (hv : v ≤ 1) :
    v ∈ (Barrier.pad cap f).vars := by
  refine CNF.mem_vars.mpr ⟨Barrier.positive,Barrier.head_positive cap f,true,?_⟩
  have casesV : v = 0 ∨ v = 1 := by omega
  rcases casesV with rfl | rfl <;> simp [Barrier.positive]

private theorem translated_avoids {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {r : Clause Nat} (hr : r ∈ translated cap f) {l : Literal Nat} (hl : l ∈ r) {v : Nat} (hv : v ≤ 1) :
    l.1 ≠ (sourceMap (Barrier.pad cap f) v).1 := by
  intro same
  obtain ⟨original,_,live,origin⟩ := translated_origin hr hl
  have impossible := source_rep_injective (Barrier.pad_width cap shape) live (banner_name_live cap f hv) (origin.symm.trans same)
  omega

theorem prepare_split {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    prepare (Barrier.raw cap f) = (banner cap f).dedup ++ payload cap f := by
  have disjoint : List.Disjoint (banner cap f) (translated cap f) := by
    intro r front back
    obtain ⟨l,hl,root⟩ := (banner_pays front).1
    exact translated_avoids shape back hl (v := 0) (by decide) root
  rw [Barrier.raw,image_residual (Barrier.pad_width cap shape)]
  change (((prefixRows cap f) ++ (f.relabel (fun v => v+(cap+3)))).map (residualRow (Barrier.pad cap f))).dedup = _
  rw [List.map_append]
  exact disjoint.dedup_append

private theorem prefix_in_domain {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (mark cap f (0,true)).1 ∈ domain (prepare (Barrier.raw cap f)) := by
  let input := prepare (Barrier.raw cap f)
  let left := mark cap f (0,true)
  let right := mark cap f (1,false)
  have apart : left.1 ≠ right.1 := by
    intro same
    have impossible := source_rep_injective (Barrier.pad_width cap shape)
      (banner_name_live cap f (v := 0) (by decide)) (banner_name_live cap f (v := 1) (by decide)) same
    omega
  have original (r : Clause Nat) (hr : r ∈ Barrier.pad cap f) : residualRow (Barrier.pad cap f) r ∈ input := by
    change residualRow (Barrier.pad cap f) r ∈ prepare (Barrier.raw cap f)
    rw [Barrier.raw,image_residual (Barrier.pad_width cap shape)]
    exact List.mem_dedup.mpr (List.mem_map_of_mem hr)
  have liveLeft : left.1 ∈ input.vars := literal_live (original _ (Barrier.head_positive cap f)) (mark_mem (by simp [Barrier.positive]))
  have liveRight : right.1 ∈ input.vars := literal_live (original _ (Barrier.head_negative cap f))
    (mark_mem (by simp [Barrier.negative,Barrier.positive,Barrier.flip]))
  have pays {r : Clause Nat} (hr : r ∈ input) {l : Literal Nat} (hl : l ∈ r) {v : Nat}
      (hv : v ≤ 1) (name : l.1 = (sourceMap (Barrier.pad cap f) v).1) : left ∈ r ∨ right ∈ r := by
    change r ∈ prepare (Barrier.raw cap f) at hr
    rw [prepare_split shape] at hr
    rcases List.mem_append.mp hr with front | back
    · exact (banner_pays (List.mem_dedup.mp front)).2
    · exact (translated_avoids shape (List.mem_dedup.mp back) hl hv name).elim
  have needsRight : Needs input left right := by
    intro r hr
    obtain ⟨seen,neg,denied⟩ := bad_mem.mp hr
    exact (pays seen neg (v := 0) (by decide) rfl).resolve_left denied
  have needsLeft : Needs input right left := by
    intro r hr
    obtain ⟨seen,neg,denied⟩ := bad_mem.mp hr
    exact (pays seen neg (v := 1) (by decide) rfl).resolve_right denied
  exact mem_domain.mpr ⟨left,rfl,(marked_exact input left).mpr
    ⟨liveLeft,.inr ⟨right,liveRight,Ne.symm apart,needsRight,needsLeft⟩⟩⟩

theorem step_within_payload {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (ReciprocalAutarky.step (prepare (Barrier.raw cap f))).Sublist (payload cap f) := by
  let keep := fun r => !(UniformAutarky.touches (domain (prepare (Barrier.raw cap f))) r)
  have erased : ((banner cap f).dedup.filter keep) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨l,hl,name⟩ := (banner_pays (List.mem_dedup.mp hr)).1
    have touched : UniformAutarky.touches (domain (prepare (Barrier.raw cap f))) r = true :=
      (UniformAutarky.touches_iff ..).mpr ⟨l,hl,List.mem_toFinset.mpr (name.symm ▸ prefix_in_domain shape)⟩
    simp [keep,touched]
  change ((prepare (Barrier.raw cap f)).filter keep).Sublist (payload cap f)
  have split := prepare_split (cap := cap) shape
  conv_lhs => rw [split]
  rw [List.filter_append,erased,List.nil_append]
  exact List.filter_sublist

theorem closure_recovers_payload {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ReciprocalAutarky.closure (prepare (Barrier.raw cap f)) = ReciprocalAutarky.closure (payload cap f) := by
  apply ReciprocalAutarky.closure_sandwich ?_ (step_within_payload shape)
  rw [prepare_split shape]
  exact List.sublist_append_right _ _

theorem support_bound (cap : Nat) (f : CNF Nat) :
    (ReciprocalAutarky.closure (payload cap f)).distinctVars.length ≤ f.distinctVars.length := by
  let out := ReciprocalAutarky.closure (payload cap f)
  let names := f.distinctVars.map (fun v => (sourceMap (Barrier.pad cap f) (v+(cap+3))).1)
  have included : out.distinctVars.toFinset ⊆ names.toFinset := by
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    have original := List.mem_dedup.mp ((ReciprocalAutarky.rounds_sublist (payload cap f) _).subset hr)
    obtain ⟨n,hn,_,eq⟩ := translated_origin original hl
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨n,CNF.mem_distinctVars.mpr hn,eq.symm⟩)
  have bound := Finset.card_le_card included
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars out)] at bound
  exact bound.trans ((List.toFinset_card_le names).trans_eq (List.length_map _))

theorem erase_hub_eq_payload {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    UniformAutarky.erase [(sourceMap (Barrier.pad cap f) 0).1] (prepare (Barrier.raw cap f)) = payload cap f := by
  let hub := (sourceMap (Barrier.pad cap f) 0).1
  let keep := fun r => !UniformAutarky.touches [hub] r
  have gone : ((banner cap f).dedup.filter keep) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨l,hl,name⟩ := (banner_pays (List.mem_dedup.mp hr)).1
    change l.1 = hub at name
    have touched : UniformAutarky.touches [hub] r = true :=
      (UniformAutarky.touches_iff ..).mpr ⟨l,hl,by simpa only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,
        Finset.mem_singleton] using name⟩
    simp [keep,touched]
  have kept : (payload cap f).filter keep = payload cap f := by
    apply List.filter_eq_self.mpr
    intro r hr
    have untouched : UniformAutarky.touches [hub] r = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hit
      obtain ⟨l,hl,name⟩ := (UniformAutarky.touches_iff ..).mp hit
      exact translated_avoids shape (List.mem_dedup.mp hr) hl (v := 0) (by decide) (by simpa [hub] using name)
    simp [keep,untouched]
  change (prepare (Barrier.raw cap f)).filter keep = _
  rw [prepare_split shape,List.filter_append,gone,kept,List.nil_append]

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.AutarkyRecovery
