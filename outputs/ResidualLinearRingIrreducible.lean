import ResidualAnchoredChainCompression
import ResidualLinearTwoPinRingLiftNative
import Mathlib.Data.List.Nodup

namespace CanonicalResidual.LinearTwoPinMinimum.RingLift

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width check_model falsifiable falsifiable_exact)

set_option maxHeartbeats 1000000

theorem realize_payload {f : CNF Nat} {r : Clause Nat} (listed : r ∈ payload f) (bits : Nat → Bool) :
    ∃ a : Nat → Bool,(binaryPart f).eval a = true ∧ ∀ l ∈ r,a l.1 = bits l.1 := by
  obtain ⟨c,i,_,rfl⟩ := payload_source listed
  let src (v : Nat) : Bool := bits (name v (2*i))
  refine ⟨src ∘ owner,binary_models f src,fun l h => ?_⟩
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp h
  simp [src,owner_name]

private theorem names_nodup {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat} (listed : r ∈ payload f) :
    (r.map Prod.fst).Nodup := by
  obtain ⟨c,i,located,rfl⟩ := payload_source listed
  obtain ⟨len,names⟩ := shape c (List.mem_iff_getElem?.mpr ⟨i,located⟩)
  have unique : (c.map Prod.fst).Nodup := by
    apply Twin.BinaryConsequences.nodup_of_full_card
    simpa only [support,List.length_map] using names.trans len.symm
  have rel : (payloadRow c i).map Prod.fst = (c.map Prod.fst).map (fun v => name v (2*i)) := by
    simp [payloadRow,Clause.relabel,List.map_map,Function.comp_def]
  rw [rel]
  exact unique.map (fun _ _ e => (name_eq.mp e).1)

private theorem names_separate {r : Clause Nat} (shape : (r.map Prod.fst).Nodup) {l m : Literal Nat}
    (hl : l ∈ r) (hm : m ∈ r) (equal : l.1 = m.1) : l = m :=
  (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst shape)).mp shape _ hl _ hm equal

private theorem payload_falsifiable {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat} (listed : r ∈ payload f) :
    ∃ a : Nat → Bool,(binaryPart f).eval a = true ∧ r.eval a = false := by
  let bits (v : Nat) := !(decide ((v,true) ∈ r))
  obtain ⟨a,frame,agrees⟩ := realize_payload listed bits
  refine ⟨a,frame,Bool.eq_false_iff.mpr fun yes => ?_⟩
  obtain ⟨⟨v,b⟩,seen,sign⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have wrong := (agrees (v,b) seen).symm.trans sign
  cases b
  · have absent : (v,true) ∉ r := by
      intro other
      have opposite : (v,true) = (v,false) := names_separate (names_nodup shape listed) other seen rfl
      exact Bool.false_ne_true (congrArg Prod.snd opposite).symm
    simp [bits,absent] at wrong
  · simp [bits,seen] at wrong

theorem payload_minimum {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat} (listed : r ∈ payload f) :
    ClauseMinimum.minimum (GuardImplicationTable.build (binaryPart f)) r = r := by
  let b := binaryPart f
  let o := GuardImplicationTable.build b
  have width : ∀ s ∈ b,s.length ≤ 2 := fun _ used => (binary_width used).le
  have distinct := names_nodup shape listed
  change r.dedup.filter (fun l => ClauseMinimum.live o l && !(r.any (ClauseMinimum.better o l))) = r
  rw [List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst distinct)]
  apply List.filter_eq_self.mpr
  intro l hl
  apply Bool.and_eq_true_iff.mpr
  constructor
  · obtain ⟨a,frame,agrees⟩ := realize_payload listed (fun _ => l.2)
    exact (check_model width [l]).mpr ⟨a,frame,by
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact agrees _ hl⟩
  · apply Bool.eq_true_of_not_eq_false
    intro reject
    have yes : r.any (ClauseMinimum.better o l) = true := by simpa using reject
    obtain ⟨m,hm,better⟩ := List.any_eq_true.mp yes
    by_cases same : l = m
    · subst m
      simp [ClauseMinimum.better] at better
    · have apart : l.1 ≠ m.1 := fun eq => same (names_separate distinct hl hm eq)
      let bits (v : Nat) := if v = l.1 then l.2 else !m.2
      obtain ⟨a,frame,agrees⟩ := realize_payload listed bits
      have live : l.eval a = true := (Literal.eval_eq_true_iff ..).mpr (by simpa [bits] using agrees l hl)
      have dead : m.eval a = false := by
        have other : a m.1 = !m.2 := by simpa [bits,Ne.symm apart] using agrees m hm
        cases hb : m.2 <;> simp [Literal.eval,hb,other]
      have implies := (GuardImplicationTable.precedes_exact width l m).mp (Bool.and_eq_true_iff.mp better).1
      exact Bool.false_ne_true (dead.symm.trans (implies a frame live))

theorem cofactor_stage_fixed {f : CNF Nat} (shape : TripleRows f) :
    ClauseMinimum.stage (cofactor f) = cofactor f := by
  unfold ClauseMinimum.stage
  split
  · rfl
  · have sameBase : base (cofactor f) = binaryPart f := smallRows_exact_of_rows shape
    have all (r) (hr : r ∈ cofactor f) :
        ClauseMinimum.reduceRow (GuardImplicationTable.build (binaryPart f)) r = some r := by
      rcases List.mem_append.mp hr with binary | body
      · simp [ClauseMinimum.reduceRow,binary_width binary]
      · obtain ⟨a,frame,off⟩ := payload_falsifiable shape body
        have test := (falsifiable_exact (fun _ h => (binary_width h).le) r).mpr ⟨a,frame,off⟩
        simp [ClauseMinimum.reduceRow,payload_width_of_rows shape body,test,payload_minimum shape body]
    rw [ClauseMinimum.scan,sameBase]
    exact (List.filterMap_eq_map_iff_forall_eq_some.mpr all).trans (List.map_id _)

theorem cofactor_no_binary_equivalent {f : CNF Nat} (shape : TripleRows f)
    {r q : Clause Nat} (used : r ∈ payload f) (short : q.length ≤ 2) :
    ¬ ClauseMinimum.Equivalent (binaryPart f) r q := by
  intro equiv
  have rIn : r ∈ cofactor f := List.mem_append_right _ used
  have long : 2 < r.length := by rw [payload_width_of_rows shape used]; decide
  have minimum := ClauseMinimum.fixed_wide_minimal (cofactor_stage_fixed shape) rIn long
    (by rwa [show base (cofactor f) = binaryPart f from smallRows_exact_of_rows shape])
  omega

private theorem decode_payload_row (r : Clause Nat) (i : Nat) :
    (payloadRow r i).relabel owner = r := by
  simp only [payloadRow,Clause.relabel,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id r)
  rintro ⟨v,b⟩ _
  change (owner (name v (2*i)),b) = (v,b)
  rw [owner_name]

theorem source_subset_lifts (f : CNF Nat) {s : CNF Nat}
    (sat : (s.relabel owner).Satisfiable) : (binaryPart f ++ s).Satisfiable := by
  obtain ⟨a,model⟩ := sat
  have keep : ∀ r ∈ s,(r.relabel owner).eval a = true := fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hr)
  apply Exists.intro (a ∘ owner)
  rw [CNF.eval_append,Bool.and_eq_true]
  exact ⟨binary_models f a,(CNF.eval_eq_true_iff ..).mpr fun r hr => by
    rw [← Clause.eval_relabel]
    exact keep r hr⟩

theorem decoded_subset {f s : CNF Nat} (sub : s ⊆ payload f) : s.relabel owner ⊆ f := by
  intro r used
  obtain ⟨r',hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨c,i,located,rfl⟩ := payload_source (sub hr)
  rw [decode_payload_row]
  exact List.mem_iff_getElem?.mpr ⟨i,located⟩

end CanonicalResidual.LinearTwoPinMinimum.RingLift
