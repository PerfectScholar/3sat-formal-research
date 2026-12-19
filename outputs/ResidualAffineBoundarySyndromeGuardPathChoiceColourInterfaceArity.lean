import ResidualAffineBoundarySyndromeGuardPathChoiceColourInterface

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (allowed)
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph adjacent)
open ColourApexFold.SquareParityPadding (Loopless)
open ChoicePairProjection (joints joints_spec supports)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def others (c : Color) : List Color := (List.finRange 3).filter (· != c)

theorem mem_others {c d : Color} : d ∈ others c ↔ d ≠ c := by
  simp [others]

theorem others_length (c : Color) : (others c).length = 2 := by
  fin_cases c <;> decide

private theorem selectBlockers {g : Graph} {p : List Pin} {u : Nat} (cs : List Color)
    (bad : ∀ c ∈ cs,openAt g p u c = false) :
    ∃ q : List Pin,q ⊆ p ∧ q.length = cs.length ∧ ∀ c ∈ cs,openAt g q u c = false := by
  induction cs with
  | nil => exact ⟨[],by simp⟩
  | cons c cs ih =>
    obtain ⟨a,ha,near,paint⟩ := blocked_iff.mp (bad c (by simp))
    obtain ⟨q,hq,size,deny⟩ := ih (fun d hd => bad d (List.mem_cons_of_mem _ hd))
    refine ⟨a::q,?_,by simp [size],?_⟩
    · intro x hx
      exact (List.mem_cons.mp hx).elim (· ▸ ha) (hq ·)
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | ht
      · exact blocked_iff.mpr ⟨a,by simp,near,paint⟩
      · obtain ⟨x,hx,near,paint⟩ := blocked_iff.mp (deny d ht)
        exact blocked_iff.mpr ⟨x,List.mem_cons_of_mem _ hx,near,paint⟩

private theorem blocks_up {g : Graph} {p q : List Pin} {u : Nat} {c : Color}
    (s : p ⊆ q) (bad : openAt g p u c = false) : openAt g q u c = false := by
  obtain ⟨x,hx,near,paint⟩ := blocked_iff.mp bad
  exact blocked_iff.mpr ⟨x,s hx,near,paint⟩

theorem bounded_blocker {g : Graph} {u v : Nat} {p : List Pin} (bad : ¬ extendible g u v p) :
    ∃ q : List Pin,q ⊆ p ∧ q.length ≤ (if adjacent g u v then 4 else 3) ∧ ¬ extendible g u v q := by
  have one (s : Nat) (gone : ∀ c : Color,openAt g p s c = false) :
      ∃ q : List Pin,q ⊆ p ∧ q.length = 3 ∧ ∀ c : Color,openAt g q s c = false := by
    obtain ⟨q,sub,len,deny⟩ := selectBlockers (List.finRange 3) (fun c _ => gone c)
    exact ⟨q,sub,len.trans (by decide),fun c => deny c (List.mem_finRange c)⟩
  have three_le : 3 ≤ (if adjacent g u v then 4 else 3) := by split <;> decide
  rcases no_extension_iff.mp bad with l | r | ⟨edge,c,clash⟩
  · obtain ⟨q,sub,len,deny⟩ := one u l
    exact ⟨q,sub,len ▸ three_le,no_extension_iff.mpr (Or.inl deny)⟩
  · obtain ⟨q,sub,len,deny⟩ := one v r
    exact ⟨q,sub,len ▸ three_le,no_extension_iff.mpr (Or.inr (Or.inl deny))⟩
  · obtain ⟨l,sl,ll,bl⟩ := selectBlockers (others c) (fun d hd => (clash d (mem_others.mp hd)).1)
    obtain ⟨r,sr,lr,br⟩ := selectBlockers (others c) (fun d hd => (clash d (mem_others.mp hd)).2)
    refine ⟨l ++ r,?_,?_,no_extension_iff.mpr (Or.inr (Or.inr ⟨edge,c,?_⟩))⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (sl ·) (sr ·)
    · simp [edge,ll,lr,others_length]
    · intro d ne
      exact ⟨blocks_up (fun _ h => List.mem_append_left _ h) (bl d (mem_others.mpr ne)),
        blocks_up (fun _ h => List.mem_append_right _ h) (br d (mem_others.mpr ne))⟩

private def unindex (p : Site × Color) : Pin := (p.1.1,p.2)

theorem prepared_projection_exact {g : Graph} (free : Loopless g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) {p : List (Site × Color)}
    (present : ∀ q ∈ p,q.1 ∈ sites g) :
    (∃ j ∈ joints (board g) (vertex a,vertex b),
      ∀ q ∈ p,supports (board g,(vertex a,vertex b)) j (offer q.1 q.2) = true) ↔
      extendible g a.1 b.1 (p.map unindex) := by
  have mapped (u : Site) (hu : u ∈ sites g) (c : Color) :
      openAt g (p.map unindex) u.1 c = true ↔
        ∀ q ∈ p,allowed (board g) (offer u c) (offer q.1 q.2) = true := by
    rw [open_iff]
    constructor
    · intro okay q hq
      apply (allowed_colours free hu (present q hq) _ _).mpr
      exact (okay (unindex q) (List.mem_map_of_mem hq)).imp_right Ne.symm
    · intro okay x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact ((allowed_colours free hu (present q hq) _ _).mp (okay q hq)).imp_right Ne.symm
  constructor
  · rintro ⟨⟨x,y⟩,seen,extension⟩
    obtain ⟨hx,hy,joint⟩ := joints_spec.mp seen
    obtain ⟨c,rfl⟩ := offer_spec.mp (PairCompatibility.live_exact.mp hx).1
    obtain ⟨d,rfl⟩ := offer_spec.mp (PairCompatibility.live_exact.mp hy).1
    exact ⟨c,d,(mapped a ha c).mpr (fun q hq => (Bool.and_eq_true_iff.mp (extension q hq)).1),
      (mapped b hb d).mpr (fun q hq => (Bool.and_eq_true_iff.mp (extension q hq)).2),
      (allowed_colours free ha hb c d).mp joint⟩
  · rintro ⟨c,d,atA,atB,compatible⟩
    exact ⟨((offer a c).2,(offer b d).2),joints_spec.mpr ⟨live_colour free ha c,live_colour free hb d,
      (allowed_colours free ha hb c d).mpr compatible⟩,
      fun q hq => Bool.and_eq_true_iff.mpr ⟨(mapped a ha c).mp atA q hq,(mapped b hb d).mp atB q hq⟩⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface
