import ResidualColourCrownRecoveryLayout

namespace CanonicalResidual.ColourApexFold.CrownRecovery

open CrownLift (lift adjacent_code)
open CrownFrame (frame tip)
open TerminalPadding.PairBank.Choice

set_option maxHeartbeats 540000

abbrev Layout := List Nat × List Nat

def representative (g : Graph) (p : Layout) (v : Nat) : Nat :=
  (p.1.find? (shareStem g p.2 v)).getD v

def representatives (g : Graph) (p : Layout) : List Edge :=
  p.1.map (fun v => (v,representative g p v))

def compressWith (g : Graph) (p : Layout) : Graph :=
  let out := SignedTwin.emit (induce g p.1,representatives g p)
  (out.1.dedup,out.2.dedup)

def compress (g : Graph) : Graph := compressWith g (layout g)

private abbrev name (u i : Nat) := CrownLift.code (tip (u+2)) i

def canonical (t : Nat) (g : Graph) (u : Nat) : Nat :=
  representative (lift t (frame g)) (layout (lift t (frame g))) (name u 0)

private theorem matching_exists {g : Graph} {t : Nat} (wide : 2 < t)
    {u i : Nat} (hu : active g u) (hi : i < t) :
    ∃ x,(layout (lift t (frame g))).1.find? (shareStem (lift t (frame g)) (layout (lift t (frame g))).2 (name u i)) =
      some x := by
  cases found : (layout (lift t (frame g))).1.find?
      (shareStem (lift t (frame g)) (layout (lift t (frame g))).2 (name u i)) with
  | some w => exact ⟨w,rfl⟩
  | none =>
    have occurs := (tips_form wide).mpr ⟨u,hu,i,hi,rfl⟩
    have yes := (share_stem_exact wide hu hi hi).mpr rfl
    exact ((List.find?_eq_none.mp found) _ occurs (by simp [yes])).elim

theorem representative_stays_in_layer {g : Graph} {t u i : Nat}
    (wide : 2 < t) (hu : active g u) (hi : i < t) :
    ∃ j < t,representative (lift t (frame g)) (layout (lift t (frame g))) (name u i) = name u j := by
  obtain ⟨picked,found⟩ := matching_exists wide hu hi
  obtain ⟨v,hv,j,hj,rfl⟩ := (tips_form wide).mp (List.mem_of_find?_eq_some found)
  have same := (share_stem_exact wide hu hi hj).mp (List.find?_some found)
  subst v
  exact ⟨j,hj,by simp [representative,found]⟩

theorem layer_representative {g : Graph} {t u i : Nat} (wide : 2 < t) (hu : active g u) (hi : i < t) :
    representative (lift t (frame g)) (layout (lift t (frame g))) (name u i) = canonical t g u := by
  let h := lift t (frame g)
  have first : 0 < t := by omega
  have congruent : (layout h).1.find? (shareStem h (layout h).2 (name u i)) =
      (layout h).1.find? (shareStem h (layout h).2 (name u 0)) := by
    apply List.find?_congr
    intro w hw
    obtain ⟨v,hv,j,hj,rfl⟩ := (tips_form wide).mp hw
    exact Bool.eq_iff_iff.mpr ((share_stem_exact wide hu hi hj).trans (share_stem_exact wide hu first hj).symm)
  obtain ⟨picked,found⟩ := matching_exists wide hu first
  unfold canonical representative
  rw [congruent,found]
  rfl

theorem canonical_injective {g : Graph} {t u v : Nat} (wide : 2 < t)
    (hu : active g u) (hv : active g v) (same : canonical t g u = canonical t g v) : u = v := by
  obtain ⟨i,hi,left⟩ := representative_stays_in_layer wide hu (show 0 < t by omega)
  obtain ⟨j,hj,right⟩ := representative_stays_in_layer wide hv (show 0 < t by omega)
  have eq := (Nat.pair_eq_pair.mp (left.symm.trans (same.trans right))).1
  unfold tip at eq
  omega

private theorem lookup_name {g : Graph} {p : Layout} {v : Nat} (hv : v ∈ p.1) :
    SignedTwin.lookup (representatives g p) v = representative g p v :=
  TileKeys.lookup_map v _ hv

theorem compress_vertices {g : Graph} {p : Layout} {x : Nat} :
    x ∈ (compressWith g p).1 ↔ x ∈ p.1 ∧ representative g p x = x := by
  change x ∈ (p.1.filter (SignedTwin.stableName (representatives g p))).dedup ↔ _
  rw [List.mem_dedup,List.mem_filter]
  constructor
  · rintro ⟨hx,stable⟩
    exact ⟨hx,by simpa [SignedTwin.stableName,lookup_name hx] using stable⟩
  · rintro ⟨hx,stable⟩
    exact ⟨hx,by simp [SignedTwin.stableName,lookup_name hx,stable]⟩

theorem induced_edge {g : Graph} {p : Layout} {e : Edge} :
    e ∈ (induce g p.1).2 ↔ e ∈ g.2 ∧ e.1 ∈ p.1 ∧ e.2 ∈ p.1 := by
  simp [induce,List.mem_filter]

theorem compress_edge {g : Graph} {p : Layout} {e : Edge} :
    e ∈ (compressWith g p).2 ↔ ∃ uv ∈ (induce g p.1).2,
      e = (representative g p uv.1,representative g p uv.2) := by
  change e ∈ ((induce g p.1).2.map (fun uv =>
    (SignedTwin.lookup (representatives g p) uv.1,SignedTwin.lookup (representatives g p) uv.2))).dedup ↔ _
  rw [List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨uv,used,rfl⟩
    have scope := (induced_edge.mp used).2
    exact ⟨uv,used,by rw [lookup_name scope.1,lookup_name scope.2]⟩
  · rintro ⟨uv,used,rfl⟩
    have scope := (induced_edge.mp used).2
    exact ⟨uv,used,by rw [lookup_name scope.1,lookup_name scope.2]⟩

theorem recovered_vertices {g : Graph} {t : Nat} (wide : 2 < t) {x : Nat} :
    x ∈ (compress (lift t (frame g))).1 ↔ ∃ u,active g u ∧ x = canonical t g u := by
  rw [compress,compress_vertices]
  constructor
  · rintro ⟨used,fixed⟩
    obtain ⟨u,hu,i,hi,rfl⟩ := (tips_form wide).mp used
    exact ⟨u,hu,fixed.symm.trans (layer_representative wide hu hi)⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨j,hj,same⟩ := representative_stays_in_layer wide hu (show 0 < t by omega)
    have named : canonical t g u = name u j := same
    rw [named]
    exact ⟨(tips_form wide).mpr ⟨u,hu,j,hj,rfl⟩,(layer_representative wide hu hj).trans named⟩

theorem recovered_adjacency {g : Graph} {t : Nat} (wide : 2 < t) {a b : Nat} :
    adjacent (compress (lift t (frame g))) a b = true ↔
      ∃ u v,active g u ∧ active g v ∧ a = canonical t g u ∧ b = canonical t g v ∧ adjacent g u v = true := by
  let h := lift t (frame g)
  have projected {x y : Nat} (edge : (x,y) ∈ (compress h).2) :
      ∃ u v,active g u ∧ active g v ∧ x = canonical t g u ∧ y = canonical t g v ∧ adjacent g u v = true := by
    obtain ⟨uv,used,eq⟩ := compress_edge.mp edge
    obtain ⟨near,left,right⟩ := induced_edge.mp used
    obtain ⟨u,hu,i,hi,eqU⟩ := (tips_form wide).mp left
    obtain ⟨v,hv,j,hj,eqV⟩ := (tips_form wide).mp right
    have link : adjacent (frame g) (tip (u+2)) (tip (v+2)) = true := by
      apply ((adjacent_code hi hj).mp ?_).1
      exact adjacent_iff.mpr (.inl (show (name u i,name v j) ∈ h.2 from
        (Prod.ext eqU eqV : uv = (name u i,name v j)) ▸ near))
    obtain ⟨s,r,leftBase,rightBase,baseEdge⟩ := CrownFrame.tips_adjacent.mp link
    have su : s = u := by omega
    have rv : r = v := by omega
    subst s
    subst r
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    exact ⟨u,v,hu,hv,p.trans (by rw [eqU]; exact layer_representative wide hu hi),
      q.trans (by rw [eqV]; exact layer_representative wide hv hj),baseEdge⟩
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with fwd | back
    · exact projected fwd
    · obtain ⟨v,u,hv,hu,right,left,link⟩ := projected back
      exact ⟨u,v,hu,hv,left,right,(adjacent_symm ..).trans link⟩
  · rintro ⟨u,v,hu,hv,rfl,rfl,edge⟩
    have hi : 0 < t := by omega
    have hj : 1 < t := by omega
    have left := (tips_form wide).mpr ⟨u,hu,0,hi,rfl⟩
    have right := (tips_form wide).mpr ⟨v,hv,1,hj,rfl⟩
    have placed := (adjacent_code hi hj).mpr ⟨CrownFrame.tips_adjacent.mpr ⟨u,v,rfl,rfl,edge⟩,by decide⟩
    rcases adjacent_iff.mp placed with fwd | back
    · exact adjacent_iff.mpr (.inl (compress_edge.mpr ⟨(name u 0,name v 1),induced_edge.mpr ⟨fwd,left,right⟩,
        Prod.ext (layer_representative wide hu hi).symm (layer_representative wide hv hj).symm⟩))
    · exact adjacent_iff.mpr (.inr (compress_edge.mpr ⟨(name v 1,name u 0),induced_edge.mpr ⟨back,right,left⟩,
        Prod.ext (layer_representative wide hv hj).symm (layer_representative wide hu hi).symm⟩))

theorem recovered_exact (g : Graph) {t : Nat} (wide : 2 < t) (k : Nat) :
    Colourable (compress (lift t (frame g))) k ↔ Colourable g k := by
  constructor
  · rintro ⟨paint,proper⟩
    refine ⟨fun u => paint (canonical t g u),fun u hu v hv edge => ?_⟩
    have liveU : active g u := ⟨hu,v,hv,edge⟩
    have liveV : active g v := ⟨hv,u,hu,(adjacent_symm ..).trans edge⟩
    exact proper _ ((recovered_vertices wide).mpr ⟨u,liveU,rfl⟩) _
      ((recovered_vertices wide).mpr ⟨v,liveV,rfl⟩) ((recovered_adjacency wide).mpr ⟨u,v,liveU,liveV,rfl,rfl,edge⟩)
  · rintro ⟨paint,proper⟩
    classical
    let restored (x : Nat) : Fin k := if h : ∃ u,active g u ∧ x = canonical t g u then paint h.choose else paint 0
    have restoredAt {u : Nat} (live : active g u) : restored (canonical t g u) = paint u := by
      let h : ∃ v,active g v ∧ canonical t g u = canonical t g v := ⟨u,live,rfl⟩
      have same := canonical_injective wide live h.choose_spec.1 h.choose_spec.2
      simpa only [restored,dite_eq_left h] using congrArg paint same.symm
    refine ⟨restored,fun x _ y _ edge => ?_⟩
    obtain ⟨u,v,hu,hv,rfl,rfl,linked⟩ := (recovered_adjacency wide).mp edge
    rw [restoredAt hu,restoredAt hv]
    exact proper u hu.1 v hv.1 linked

end CanonicalResidual.ColourApexFold.CrownRecovery
