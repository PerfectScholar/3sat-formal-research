import ResidualNAEWireSemantics

namespace CanonicalResidual.NAE

open Cslib.Logic.PL
open LocalRefutation (Survives ClosedAssignment)

private def MatchingRows (f g : CNF Nat) : Prop :=
  ∀ r ∈ f, ∃ q ∈ g, r.Perm q

private theorem survives_matching {f g : CNF Nat} (rel : MatchingRows f g)
    {d : Nat} {s : Finset Nat} {a : Nat → Bool} (h : Survives d g s a) : Survives d f s a := by
  have closed {s : Finset Nat} {a : Nat → Bool} (old : ClosedAssignment g s a) :
      ClosedAssignment f s a := by
    intro r hr short
    obtain ⟨q,hq,perm⟩ := rel r hr
    have size := (perm.filter (fun l => decide (l.1 ∉ s))).length_eq
    obtain ⟨known,model⟩ := old q hq (size ▸ short)
    obtain ⟨l,listed,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
    exact ⟨fun l hl => known l (perm.mem_iff.mp hl),
      (Clause.eval_eq_true_iff ..).mpr ⟨l,perm.mem_iff.mpr listed,yes⟩⟩
  induction d generalizing s a with
  | zero => exact closed h
  | succ d ih =>
    refine ⟨closed h.1,fun v => ?_⟩
    obtain ⟨t,b,ext,known,next⟩ := h.2 v
    exact ⟨t,b,ext,known,ih next⟩

private theorem matching_encoded (rs : Rows) (unique : ∀ r ∈ rs, r.Nodup) :
    MatchingRows (encodeRows rs) (encode (edgesOf rs)) := by
  intro c hc
  obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hc
  have same : r.Perm r.toFinset.toList := (List.perm_ext_iff_of_nodup
    (unique r hr) (Finset.nodup_toList _)).mpr (by simp)
  have member (b : Bool) : row r.toFinset b ∈ encode (edgesOf rs) :=
    mem_encode.mpr ⟨_,mem_edgesOf.mpr ⟨r,hr,rfl⟩,b,rfl⟩
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨_,member true,same.map _⟩
  · exact ⟨_,member false,same.map _⟩

private theorem unitSurvival_seed_pair {edges : Hypergraph} (size : ThreeUniform edges)
    (u v : Nat) (a : Nat → Bool) :
    Coloring (Internal edges {u,v}) a := by
  intro e he
  obtain ⟨used,inside⟩ := Finset.mem_filter.mp he
  have small := (Finset.card_le_card inside).trans (DistinctSupports.card_pair u v)
  rw [size e used] at small
  omega

theorem encodedRows_probe_declines {rs : Rows} {d : Nat}
    (size : ThreeUniform (edgesOf rs)) (unique : ∀ r ∈ rs, r.Nodup)
    (expand : LargeUnions (edgesOf rs) d) : Probe.scan d (encodeRows rs) = false := by
  have noEdge : Coloring (Internal (edgesOf rs) ∅) (fun _ => false) := by
    intro e he
    obtain ⟨used,inside⟩ := Finset.mem_filter.mp he
    have bound := Finset.card_le_card inside
    rw [size e used,Finset.card_empty] at bound
    omega
  obtain ⟨domain,a,_,model⟩ := survives_from_seed (d := d) size expand
    (seed := ∅) (by simp) (by simp) noEdge
  have survives := survives_matching (matching_encoded rs unique) model
  apply Bool.eq_false_iff.mpr
  intro refutes
  exact LocalRefutation.trace_excludes_survival (Probe.scan_trace _ _ refutes) _ _ survives

theorem encodedRows_pin_declines {rs : Rows} {d : Nat}
    (size : ThreeUniform (edgesOf rs)) (unique : ∀ r ∈ rs, r.Nodup)
    (expand : LargeUnions (edgesOf rs) (d+2))
    {u v : Nat} (different : u ≠ v) (s t : Bool) :
    Probe.scan d (((encodeRows rs).restrict u s).restrict v t) = false := by
  let σ : Nat → Bool := Function.update (Function.update (fun _ => false) u s) v t
  have first : σ u = s := by simp [σ,Function.update_of_ne different]
  have last : σ v = t := by simp [σ]
  have two := DistinctSupports.card_pair u v
  obtain ⟨domain,a,extend,model⟩ := survives_from_seed (d := d) size expand
    (seed := {u,v}) (a := σ) (two.trans (by decide)) (by omega) (unitSurvival_seed_pair size u v σ)
  have survives := survives_matching (matching_encoded rs unique) model
  have knownU : u ∈ ({u,v} : Finset Nat) := by simp
  have knownV : v ∈ ({u,v} : Finset Nat) := by simp
  have right := (survives.restrict (extend.1 knownU)).restrict (extend.1 knownV)
  rw [(extend.2 u knownU).trans first,(extend.2 v knownV).trans last] at right
  apply Bool.eq_false_iff.mpr
  intro refutes
  exact LocalRefutation.trace_excludes_survival (Probe.scan_trace _ _ refutes) _ _ right

theorem encodedRows_depth_fixed {rs : Rows} {d : Nat}
    (size : ThreeUniform (edgesOf rs)) (unique : ∀ r ∈ rs, r.Nodup)
    (expand : LargeUnions (edgesOf rs) (d+2)) :
    HornPair.runWith (HornPair.evidenceAt d) (encodeRows rs) = encodeRows rs := by
  apply HornPair.runWith_fixed_of_empty
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨u,v,b⟩ member
  have lt := ((HornPair.pair_iff ..).mp member).2.2
  have misses := encodedRows_pin_declines size unique expand (Nat.ne_of_lt lt) false
    (!(SignedPropagationSubstitution.signedValue false b))
  simp [HornPair.detectsAt,HornPair.badPhase,misses]

theorem wired_fixed {cap : Nat} (g : EqualityGadget (cap+2)) (f : CNF Nat) :
    ∀ d ≤ cap, HornPair.runWith (HornPair.evidenceAt d) (encodeRows (wiredRows g f)) =
      encodeRows (wiredRows g f) := by
  intro d allowed
  apply encodedRows_depth_fixed (uniform_of_rows (fun _ => wiredRows_shape g f))
    (fun r hr => (wiredRows_shape g f hr).2)
  exact fun t sub live count => wired_expands g f t sub live (by omega)

theorem wired_probe_declines {cap : Nat} (g : EqualityGadget (cap+2)) (f : CNF Nat) :
    ∀ d ≤ cap, Probe.scan d (encodeRows (wiredRows g f)) = false := by
  intro d allowed
  apply encodedRows_probe_declines (uniform_of_rows (fun _ => wiredRows_shape g f))
    (fun r hr => (wiredRows_shape g f hr).2)
  exact fun t sub live count => wired_expands g f t sub live (by omega)

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.encodedRows_depth_fixed
#print axioms CanonicalResidual.NAE.wired_fixed
#print axioms CanonicalResidual.NAE.wired_probe_declines
