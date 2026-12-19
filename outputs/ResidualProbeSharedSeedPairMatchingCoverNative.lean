import ResidualProbeSharedSeedPairMatchingCover

/-! Bit-time accounting for minimum bipartite cover recovery. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.MatchingCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Pivot (drop)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev S := encPair Es Ns
private abbrev P := encPair Es E

set_option maxHeartbeats 1250000

theorem choose_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => choose p.1 p.2) P N := by
  let graph := fst Es E
  let edge := snd Es E
  let size := (length_list E).comp graph
  let leftDrop := Components.drop_poly.comp (graph.prod (cons' edge.fst' (const ([] : List Nat))))
  let rightDrop := Components.drop_poly.comp (graph.prod (cons' edge.snd' (const ([] : List Nat))))
  let left := optionGetDWithInput (pair_minimum_poly.comp leftDrop) size
  let right := optionGetDWithInput (pair_minimum_poly.comp rightDrop) size
  exact ((unary_le' left right).ite edge.fst' edge.snd').of_enc_eq
    (fun p => by simp [choose,Function.comp_apply])

theorem tick_poly : ComputableInPolyTime tick S S := by
  let graph := fst Es Ns
  let saved := snd Es Ns
  let first := listGetDWithInput graph (const (encOut := U) 0) ((0,0) : Nat × Nat)
  let u := choose_poly.comp (graph.prod first)
  let added := cons' u saved
  let remainder := Components.drop_poly.comp (graph.prod (cons' u (const ([] : List Nat))))
  let ready := (listIsEmpty' E).comp graph
  have whole := ready.ite (id' (encIn := S)) (remainder.prod added)
  exact whole.of_enc_eq (fun q => by
    cases h : q.1 with
    | nil => simp [tick,h]
    | cons e es => simp [tick,h,List.getD])

private theorem storage (es : Edges) (i : Nat) :
    ((tick^[i]) (es,[])).1.Sublist es ∧ ((tick^[i]) (es,[])).2 ⊆ vertices es ∧
    ((tick^[i]) (es,[])).1.length+((tick^[i]) (es,[])).2.length ≤ es.length := by
  induction i with
  | zero => exact ⟨List.Sublist.refl _,List.nil_subset _,by simp⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    let q : State := (tick^[i]) (es,[])
    exact ⟨(tick_sublist q).trans ih.1,
      (fun _ hx => (List.mem_append.mp (tick_names q hx)).elim
        (fun h => ih.2.1 h) (fun h => Pivot.vertices_mono ih.1.subset h)),
      (tick_count q).trans (by simpa using ih.2.2)⟩

private theorem label_length {es : Edges} {v : Nat} (seen : v ∈ vertices es) :
    (N v).length ≤ (Es es).length := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp seen
  have size := length_le_encList_of_mem E he
  change (encPair N N e).length ≤ (Es es).length at size
  rw [length_encPair] at size
  rcases side with h | h <;> rw [h] <;> omega

theorem recover_poly : ComputableInPolyTime recover Es Ns := by
  have start : ComputableInPolyTime (fun es : Edges => (es,[])) Es S :=
    id'.prod (const ([] : List Nat))
  have rows : PolyBounded (fun es => (Es es).length) (fun es => es.length) := by
    simpa only [encUnary_apply,List.length_replicate] using (length_list E).polyBounded_length
  have bound : PolyBounded (fun es => (Es es).length)
      (fun es => 2*(Es es).length+1+es.length*(2*(Es es).length+1)) := by
    have plus : PolyBounded (fun es => (Es es).length) (fun es => 2*(Es es).length+1) :=
      ((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)
    exact plus.add (rows.mul plus)
  have execute := ComputableInPolyTime.iterate (length_list E) start tick_poly bound (fun es i _ => by
    let q : State := (tick^[i]) (es,[])
    obtain ⟨sub,names,count⟩ := storage es i
    have edgeBits : (Es q.1).length ≤ (Es es).length := length_encList_sublist E sub
    have nameCount : q.2.length ≤ es.length := by change q.1.length+q.2.length ≤ es.length at count; omega
    have all : (Ns q.2).length ≤ q.2.length*(2*(Es es).length+1) :=
      length_encList_le N _ (fun _ h => label_length (names h))
    have exponent := all.trans (Nat.mul_le_mul_right (2*(Es es).length+1) nameCount)
    change (S q).length ≤ _
    rw [length_encPair]
    omega)
  exact (snd Es Ns).comp execute

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.MatchingCover
