import ResidualRecursiveSeparatorTwoHubsData

namespace CanonicalResidual.FourCube.RecursiveSeparator.Examples

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)
open Unate (Phases)
open BoundaryStates (MajorityClosed)

private theorem ready_same {p q : Query} (short : p.1 = q.1) (wide : p.2.1 = q.2.1)
    (ok : ComponentFrames.ready (q,ComponentFrames.parts q) = true) :
    ComponentFrames.ready (p,ComponentFrames.parts p) = true := by
  simpa only [ComponentFrames.ready,ComponentFrames.parts,ComponentFrames.frame,short,wide] using ok

theorem both_ready (b c : Bool) : ComponentFrames.ready (both b c,ComponentFrames.parts (both b c)) = true := by
  obtain ⟨s,w⟩ := same_after_two b c
  exact ready_same s w (ready_unary_append (ComponentFrames.Examples.family_ready 12 true) _ (small b c))

private theorem complete_of_ready {q : Query} (ok : ComponentFrames.ready (q,ComponentFrames.parts q) = true) :
    complete (collect (discover 0) (q,ComponentFrames.parts q)) = true :=
  complete_iff.mpr fun u hu => discovered_direct (ComponentFrames.ready_local ok u hu).2

private theorem hub_live {q : Query} {v : Nat} (connected : connectedBy (ComponentFrames.frame q) v = true) :
    v ∈ (bg q).distinctVars := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp connected).1

private theorem complete_connected {q : Query} {v k : Nat} (connected : connectedBy (ComponentFrames.frame q) v = true)
    (ne : ComponentFrames.noEmpty (ComponentFrames.frame q) = true)
    (hasPlan : ∃ a,discover k (ComponentFrames.frame q) = some a) :
    complete (collect (discover k) (q,ComponentFrames.parts q)) = true := by
  apply complete_iff.mpr
  intro u listed
  rw [(single_part connected ne u).mp listed]
  exact hasPlan

theorem outer_complete (b : Bool) :
    complete (collect (discover 1) (Separator.after (ComponentFrames.frame doubleJoined) 7 b)) = true := by
  apply complete_connected (q := outer b) (outer_flags b).1 (outer_flags b).2
  have lo : complete (collect (discover 0) (Separator.after (ComponentFrames.frame (outer b)) 6 false)) = true :=
    complete_of_ready (q := both b false) (both_ready b false)
  have hi : complete (collect (discover 0) (Separator.after (ComponentFrames.frame (outer b)) 6 true)) = true :=
    complete_of_ready (q := both b true) (both_ready b true)
  exact discovered_of_cut (p := ComponentFrames.frame (outer b)) (hub_live (q := outer b) (outer_flags b).1) lo hi

private theorem root_complete : complete (assembled 2 doubleJoined) = true :=
  complete_connected (q := doubleJoined) root_flags.1 root_flags.2
    (discovered_of_cut (p := ComponentFrames.frame doubleJoined)
      (hub_live (q := doubleJoined) root_flags.1) (outer_complete false) (outer_complete true))

theorem depth_two_ready : ready (doubleJoined,assembled 2 doubleJoined) = true := by
  have shape : Context.widthCheck doubleJoined.1 = true ∧
      (doubleJoined.2.1.all (fun r => decide (r.length ≤ 3))) = true := by decide +kernel
  exact Bool.and_eq_true_iff.mpr ⟨shape.1,Bool.and_eq_true_iff.mpr ⟨shape.2,root_complete⟩⟩

private theorem room_fails_for_part {p : Query} {u : Phases} (part : u ∈ ComponentFrames.parts p)
    (no : PackedCover.room (ComponentFrames.localInput u) = false) :
    ComponentFrames.ready (p,ComponentFrames.parts p) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact Bool.false_ne_true (no.symm.trans (ComponentFrames.ready_local yes u part).2)

theorem single_cut_unavailable : Separator.choose (ComponentFrames.frame doubleJoined) = none := by
  apply List.find?_eq_none.mpr
  intro packet seen yes
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp seen
  obtain ⟨joined,ne,no⟩ := every_single_cut_over_budget v hv
  have part := (single_part joined ne (ComponentFrames.frame (cutTrue v))).mpr rfl
  have reject := room_fails_for_part part no
  exact Bool.false_ne_true (reject.symm.trans (Bool.and_eq_true_iff.mp yes).2)

theorem no_one_level_plan : discover 1 (ComponentFrames.frame doubleJoined) = none := by
  have baseMiss : PackedCover.room (ComponentFrames.localInput (ComponentFrames.frame doubleJoined)) = false := by
    decide +kernel
  cases e : discover 1 (ComponentFrames.frame doubleJoined) with
  | none => rfl
  | some t =>
    rcases (available_succ 0 _).mp ⟨t,e⟩ with room | ⟨v,hv,_,hi⟩
    · exact (Bool.false_ne_true (baseMiss.symm.trans room)).elim
    · obtain ⟨joined,ne,no⟩ := every_single_cut_over_budget v hv
      have member : ComponentFrames.frame (cutTrue v) ∈ (Separator.after (ComponentFrames.frame doubleJoined) v true).2 :=
        (single_part joined ne (ComponentFrames.frame (cutTrue v))).mpr rfl
      obtain ⟨a,found⟩ := complete_iff.mp hi _ member
      simp [discover,no] at found

def resulting : CNF Nat := (ComponentFrames.Examples.formula 12 ++ links1) ++ links2

theorem resulting_exact (a : Nat → Bool) : Guarded.Holds doubleJoined a ↔ resulting.eval a = true := by
  change ((base.1 ++ links1) ++ links2 : CNF Nat).eval a = true ∧ base.2.1.eval a = true ∧ Models base.2.2 a ↔ _
  simp only [resulting,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨x,y⟩,z⟩,g,m⟩
    exact ⟨⟨(ComponentFrames.Examples.positive_exact 12 a).mp ⟨x,g,m⟩,y⟩,z⟩
  · rintro ⟨⟨x,y⟩,z⟩
    obtain ⟨x,g,m⟩ := (ComponentFrames.Examples.positive_exact 12 a).mpr x
    exact ⟨⟨⟨x,y⟩,z⟩,g,m⟩

private theorem resulting_width : Context.Binary resulting := by decide +kernel

theorem depth_two_compiles : ∃ g,synth 2 doubleJoined = some g := by
  apply synth_of_majority depth_two_ready
  intro a b c ha hb hc
  exact (resulting_exact _).mpr (BinaryCoreSummary.widthTwo_majority _ resulting_width a b c
    ((resulting_exact _).mp ha) ((resulting_exact _).mp hb) ((resulting_exact _).mp hc))

end CanonicalResidual.FourCube.RecursiveSeparator.Examples
