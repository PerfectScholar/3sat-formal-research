import ResidualClosedComponentSqueezeTriangleImage
import ResidualPositiveWitnessProjection
import ResidualPureSweepNative

/-! The cleaned hard encoding exposes exactly its surviving copy variables to the positive-row selector. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget pad)
open LinearEncoding (Indexed original)
open ClosedComponentSqueeze (trim trim_origin)
open SemanticSupport.ForcedFlood (guard_row_kind)
open SemanticSupport.ForcedFlood.Detach (squeeze learned)
open TwoTerminal.SignedIncidence (inside eligible)
open TwoTerminal.SignedIncidence.PositiveWitness (target_exact)

set_option maxHeartbeats 2200000

local notation "shrink" => ClosedComponentSqueeze.normalize
local notation "marked" => TwoTerminal.SignedIncidence.PositiveWitness.targets

private def removedByUnits (cap : Nat) (f : CNF Nat) : Finset Nat :=
  (((trim cap f) ++ learned cap (trim cap f)).unitTrail.map Prod.fst).toFinset

private theorem normalize_mask {cap : Nat} {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ shrink cap f) (nonempty : r ≠ []) :
    ∃ q ∈ f, r = q.filter (fun l => decide (l.1 ∉ removedByUnits cap f)) := by
  have middle : r ∈ squeeze cap (trim cap f) := (trim_origin used nonempty).1
  have restricted := middle
  rw [squeeze,CNF.unitPropagate_eq_restrictList] at restricted
  obtain ⟨q,hq,shaped⟩ := HornPair.restrictList_view restricted
  rcases List.mem_append.mp hq with old | learnedNow
  · refine ⟨q,(trim_origin old ?_).1,shaped⟩
    intro nil
    exact nonempty (by simp [shaped,nil])
  · have subset : r.Sublist q := shaped ▸ List.filter_sublist
    have width := subset.length_le
    rcases guard_row_kind learnedNow with nil | ⟨l,_,nil⟩
    · exact (nonempty (List.sublist_nil.mp (nil ▸ subset))).elim
    · have pos := List.length_pos_of_ne_nil nonempty
      have tiny : q.length = 1 := by simp [nil]
      exact (CNF.length_ne_one_of_mem_unitPropagate middle (by omega)).elim

attribute [local irreducible] removedByUnits

private theorem normalize_no_unit {cap : Nat} {f : CNF Nat} {r : Clause Nat} (seen : r ∈ shrink cap f) :
    r.length ≠ 1 := by
  intro one
  have nonempty : r ≠ [] := fun empty => by simp [empty] at one
  exact CNF.length_ne_one_of_mem_unitPropagate (trim_origin seen nonempty).1 one

private theorem relabel_id (r : Clause Nat) : r.relabel id = r := by
  change r.map (Prod.map id id) = r
  calc
    _ = r.map id := List.map_congr_left (fun ⟨_,_⟩ _ => rfl)
    _ = r := List.map_id _

private theorem original_presentation (g : Gadget) (f : CNF Nat) :
    Presented g f (encode g f) id := by
  have same : (encode g f).relabel id = encode g f :=
    (List.map_congr_left (fun r _ => relabel_id r)).trans (List.map_id _)
  unfold Presented
  rw [same]
  exact ⟨fun r h => ⟨r,h,List.Perm.refl _⟩,fun r h => ⟨r,h,List.Perm.refl _⟩⟩

def bareLink (s : Site) : Clause Nat := [(copy s,false),(original (reads s).1,(reads s).2)]

def prepared (g : Gadget) (cap : Nat) (f : CNF Nat) : CNF Nat :=
  PureSweep.prepare ((shrink cap (encode g f)).dedup)

theorem prepared_both (g : Gadget) (cap : Nat) (f : CNF Nat) :
    PureSweep.BothSigns (prepared g cap f) := PureSweep.prepare_both _

theorem prepared_sat (g : Gadget) (cap : Nat) {f : CNF Nat} (exactThree : ∀ r ∈ f,r.length = 3) :
    (prepared g cap f).Satisfiable ↔ f.Satisfiable := by
  let g₀ := shrink cap (encode g f)
  have dedup : CNF.Satisfiable g₀.dedup ↔ g₀.Satisfiable := by
    exact exists_congr (fun _ => by rw [WidthThreeProjection.dedup_eval])
  exact (PureSweep.prepare_sat _).trans (dedup.trans
    ((ClosedComponentSqueeze.normalize_sat _ _).trans (encode_exact g exactThree)))

attribute [local irreducible] ClosedComponentSqueeze.normalize Encoding.encode in
theorem prepared_poly (g : Gadget) (cap : Nat) : ComputableInPolyTime (prepared g cap) encCNF encCNF :=
  (PureSweep.prepare_poly.comp ((AutarkyProfile.dedup_poly BatchBinary.encRow).comp
    ((ClosedComponentSqueeze.normalize_poly cap).comp (encode_poly g)))).of_enc_eq (fun f => by rw [prepared]; rfl)

theorem prepared_row_shape {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {r : Clause Nat} (seen : r ∈ prepared g cap f) :
    r = [] ∨ (∃ p ∈ f.zipIdx, r = (core p).filter (fun l => decide (l.1 ∉ removedByUnits cap (encode g f)))) ∨
      ∃ s ∈ sites f, r = bareLink s := by
  by_cases empty : r = []
  · exact .inl empty
  · have reduced : r ∈ shrink cap (encode g f) :=
      List.mem_dedup.mp ((PureSweep.prepare_sublist _).subset seen)
    obtain ⟨q,origin,shaped⟩ := normalize_mask reduced empty
    have shown := original_presentation g f
    rcases List.mem_append.mp origin with skeletonRow | padRow
    · rcases List.mem_append.mp skeletonRow with coreRow | linkRow
      · obtain ⟨p,listed,rfl⟩ := List.mem_map.mp coreRow
        exact .inr (.inl ⟨p,listed,shaped⟩)
      · obtain ⟨s,listed,rfl⟩ := List.mem_map.mp linkRow
        have gone := (normalize_removes_all_sites (Function.injective_id) shown fits listed).1
        have erased : (guard g s).1 ∈ removedByUnits cap (encode g f) := by
          by_contra off
          have still : guard g s ∈ r := by
            rw [shaped]
            exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              decide_eq_true off⟩
          exact gone (CNF.mem_vars.mpr ⟨r,reduced,g.port.2,still⟩)
        have filtered : r = (bareLink s).filter (fun l => decide (l.1 ∉ removedByUnits cap (encode g f))) := by
          rw [shaped]
          have blocked : decide ((guard g s).1 ∉ removedByUnits cap (encode g f)) = false := by simp [erased]
          simp only [link,bareLink,List.filter_cons,List.filter_nil,blocked,Bool.false_eq_true,ite_false]
        have atleast : 2 ≤ r.length := by
          have positive := List.length_pos_of_ne_nil empty
          have notOne := normalize_no_unit reduced
          omega
        have subset : r.Sublist (bareLink s) := filtered ▸ List.filter_sublist
        have same : r.length = (bareLink s).length := Nat.le_antisymm subset.length_le atleast
        exact .inr (.inr ⟨s,listed,subset.eq_of_length same⟩)
    · obtain ⟨s,listed,fromPad⟩ := List.mem_flatMap.mp padRow
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r empty
      have old : l ∈ q := by rw [shaped] at hl; exact (List.mem_filter.mp hl).1
      have part := rename_member_pad (name := id) fromPad (relabel_id q ▸ old)
      have gone := normalize_removes_all_sites (Function.injective_id) shown fits listed
      have active := CNF.mem_vars.mpr ⟨r,reduced,l.2,hl⟩
      exact (part.elim (fun used => gone.2 _ used active) (fun eq => gone.1 (eq ▸ active))).elim

theorem copies_distinct {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (same : copy s = copy t) : s = t := by
  obtain ⟨hp,hj⟩ := site_mem.mp hs
  obtain ⟨hq,hk⟩ := site_mem.mp ht
  unfold copy key at same
  exact Prod.ext (LinearEncoding.same_index hp hq (by omega)) (by omega)

theorem copies_odd (s : Site) : copy s % 2 = 1 := by unfold copy; omega

theorem source_even (v : Nat) : original v % 2 = 0 := by unfold original; omega

theorem core_slot {p : Indexed} {l : Literal Nat} (hit : l ∈ core p) :
    ∃ j < 3, l = (copy (p,j),true) := by
  simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h | h | h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩

private theorem copy_owner {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {s : Site} (hs : s ∈ sites f) {r : Clause Nat} (hr : r ∈ prepared g cap f) {bit : Bool}
    (hit : (copy s,bit) ∈ r) :
    r = if bit then (core s.1).filter (fun l => decide (l.1 ∉ removedByUnits cap (encode g f))) else bareLink s := by
  rcases prepared_row_shape fits hr with rfl | ⟨p,hp,shaped⟩ | ⟨t,ht,shaped⟩
  · simp at hit
  · have here : (copy s,bit) ∈ core p := by rw [shaped] at hit; exact (List.mem_filter.mp hit).1
    obtain ⟨j,hj,eq⟩ := core_slot here
    have same := copies_distinct hs (site_mem.mpr ⟨hp,hj⟩) (congrArg Prod.fst eq)
    have polarity : bit = true := congrArg Prod.snd eq
    simp only [polarity,ite_true,show s.1 = p from congrArg Prod.fst same,shaped]
  · rw [shaped] at hit
    simp only [bareLink,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with copyEq | sourceEq
    · have same := copies_distinct hs ht (congrArg Prod.fst copyEq)
      have polarity : bit = false := congrArg Prod.snd copyEq
      simp only [polarity,Bool.false_eq_true,ite_false,same,shaped]
    · have parity : copy s % 2 = original (reads t).1 % 2 :=
        congrArg (· % 2) (congrArg Prod.fst sourceEq)
      exact (Nat.one_ne_zero ((copies_odd s).symm.trans (parity.trans (source_even _)))).elim

theorem live_copy_eligible {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {s : Site} (hs : s ∈ sites f) (live : copy s ∈ (prepared g cap f).vars) :
    copy s ∈ inside (prepared g cap f) := by
  let source := prepared g cap f
  have count (b : Bool) : AutarkyProfile.occurrences source (copy s,b) = 1 := by
    obtain ⟨r,hr,hl⟩ := prepared_both g cap f _ live b
    let mentions := source.filter (fun q => q.contains (copy s,b))
    have existsRow : r ∈ mentions := List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr hl⟩
    have unique : source.Nodup :=
      (List.nodup_dedup (shrink cap (encode g f))).sublist (PureSweep.prepare_sublist _)
    have only : mentions ⊆ [r] := by
      intro q used
      obtain ⟨hq,there⟩ := List.mem_filter.mp used
      exact List.mem_singleton.mpr ((copy_owner fits hs hq (List.contains_iff_mem.mp there)).trans
        (copy_owner fits hs hr hl).symm)
    have upper : mentions.length ≤ 1 := by
      simpa only [List.length_singleton] using
        ((show mentions.Nodup from unique.filter _).length_le_of_subset only)
    have lower := List.length_pos_of_mem existsRow
    change mentions.length = 1
    omega
  apply List.mem_filter.mpr
  refine ⟨CNF.mem_distinctVars.mpr live,?_⟩
  change ((AutarkyProfile.occurrences source (copy s,false) == 1) &&
    (AutarkyProfile.occurrences source (copy s,true) == 1)) = true
  rw [count false,count true]
  rfl

theorem live_copies_exact {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {v : Nat} : v ∈ marked (prepared g cap f) ↔ ∃ s ∈ sites f, v = copy s ∧ v ∈ (prepared g cap f).vars := by
  constructor
  · intro hit
    obtain ⟨_,r,hr,all,atR⟩ := target_exact.mp hit
    have live := CNF.mem_vars.mpr ⟨r,hr,true,atR⟩
    rcases prepared_row_shape fits hr with rfl | ⟨p,listed,shaped⟩ | ⟨s,_,shaped⟩
    · simp at atR
    · rw [shaped] at atR
      obtain ⟨j,hj,place⟩ := core_slot (List.mem_filter.mp atR).1
      exact ⟨(p,j),site_mem.mpr ⟨listed,hj⟩,congrArg Prod.fst place,live⟩
    · exact (Bool.false_ne_true (all (copy s,false) (shaped.symm ▸
        (List.mem_cons_self : (copy s,false) ∈ bareLink s)))).elim
  · rintro ⟨s,hs,rfl,live⟩
    obtain ⟨r,hr,onRow⟩ := prepared_both g cap f _ live true
    have asCore := copy_owner fits hs hr onRow
    refine target_exact.mpr ⟨live_copy_eligible fits hs live,r,hr,?_,onRow⟩
    intro l used
    have known : l ∈ core s.1 := by
      simp only at asCore
      rw [asCore] at used
      exact (List.mem_filter.mp used).1
    obtain ⟨j,_,reads⟩ := core_slot known
    exact congrArg Prod.snd reads

theorem copy_negative_owner {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {s : Site} (hs : s ∈ sites f) {r : Clause Nat} (hr : r ∈ prepared g cap f) (hit : (copy s,false) ∈ r) :
    r = bareLink s := by
  simpa only [Bool.false_eq_true,ite_false] using copy_owner fits hs hr hit

theorem copy_positive_slots {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {s : Site} (hs : s ∈ sites f) {r : Clause Nat} (hr : r ∈ prepared g cap f) (hit : (copy s,true) ∈ r)
    {l : Literal Nat} (lit : l ∈ r) : ∃ j < 3, l = (copy (s.1,j),true) := by
  have actual := copy_owner fits hs hr hit
  simp only at actual
  rw [actual] at lit
  exact core_slot (List.mem_filter.mp lit).1

theorem nonempty_touches_witness {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {r : Clause Nat} (hr : r ∈ prepared g cap f) (nonempty : r ≠ []) :
    ∃ l ∈ r,l.1 ∈ marked (prepared g cap f) := by
  obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil r nonempty
  rcases prepared_row_shape fits hr with empty | ⟨p,listed,shaped⟩ | ⟨s,listed,shaped⟩
  · exact (nonempty empty).elim
  · have parent : l ∈ core p := by rw [shaped] at used; exact (List.mem_filter.mp used).1
    obtain ⟨j,hj,eq⟩ := core_slot parent
    refine ⟨l,used,(live_copies_exact fits).mpr ⟨(p,j),site_mem.mpr ⟨listed,hj⟩,congrArg Prod.fst eq,?_⟩⟩
    exact CNF.mem_vars.mpr ⟨r,hr,l.2,used⟩
  · have marker : (copy s,false) ∈ r := shaped.symm ▸ List.mem_cons_self
    exact ⟨(copy s,false),marker,(live_copies_exact fits).mpr
      ⟨s,listed,rfl,CNF.mem_vars.mpr ⟨r,hr,false,marker⟩⟩⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness
