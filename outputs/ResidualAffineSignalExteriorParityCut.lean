import ResidualAffineSignalExteriorMixedSmall

/-! A fifth feasible exterior profile can require a parity bit. A single
scan locates a coordinate shared with exactly two positive profiles, and
two scans locate their separate differences. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut

open Cslib Cslib.Logic.PL PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases accepts hull hull_accepts hull_shape row_yes_exact accepts_exact)
open AffineHull (bit blend)
open MixedSummary.Small (Stamped stamped_eq pair_supported)

set_option maxRecDepth 7100
set_option maxHeartbeats 3300000

abbrev Request := Names × Pins × Phases
abbrev Cut := Nat × Nat × Nat

def agrees (p : Pins × Pins × Nat) : Bool := bit p.1 p.2.2 == bit p.2.1 p.2.2
def matching (q : Request × Nat) : Phases := q.1.2.2.filter fun t => agrees (t,q.1.2.1,q.2)
def pivot (q : Request) : Option Nat := q.1.find? fun v => (matching (q,v)).length == 2
def difference (q : Names × Pins × Pins) : Option Nat := q.1.find? fun v => !agrees (q.2.1,q.2.2,v)

def arms (q : Request × Nat) : Option Cut :=
  let near := matching q
  let first := difference (q.1.1,near.headD [],q.1.2.1)
  let second := difference (q.1.1,near.tail.headD [],q.1.2.1)
  first.bind fun w => second.map fun z => (q.2,w,z)

def parity (q : Pins × Nat × Nat) : Bool := bit q.1 q.2.1 + bit q.1 q.2.2

def separates (q : Pins × Cut × Pins) : Bool :=
  !agrees (q.2.2,q.1,q.2.1.1) || !(parity (q.2.2,q.2.1.2) == parity (q.1,q.2.1.2))

def cut (q : Request) : Option Cut :=
  (pivot q).bind fun v => (arms (q,v)).filter fun c => q.2.2.all fun t => separates (q.2.1,c,t)

private theorem mem_matching {ns : Names} {p t : Pins} {positive : Phases} {v : Nat} :
    t ∈ matching ((ns,p,positive),v) ↔ t ∈ positive ∧ bit t v = bit p v := by
  simp [matching,agrees]

private theorem difference_some {ns : Names} {p t : Pins} {w : Nat} (found : difference (ns,t,p) = some w) :
    w ∈ ns ∧ bit t w ≠ bit p w :=
  ⟨List.mem_of_find?_eq_some found,by simpa [agrees] using List.find?_some found⟩

private theorem difference_exists {ns : Names} {p t : Pins} (form : Stamped ns p) (other : Stamped ns t)
    (different : t ≠ p) : ∃ w,difference (ns,t,p) = some w := by
  cases h : difference (ns,t,p) with
  | some w => exact ⟨w,rfl⟩
  | none =>
    have same : ∀ w ∈ ns,bit t w = bit p w := by
      intro w used
      simpa [agrees] using List.find?_eq_none.mp h w used
    exact (different (stamped_eq other form same)).elim

theorem partition_length {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter fun x => !f x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases hx : f x <;> simp [hx,← ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem match_at_most_two {ns : Names} {p : Pins} {positive : Phases}
    (form : Stamped ns p) (stamped : ∀ t ∈ positive,Stamped ns t) (missing : p ∉ positive)
    (cap : positive.length ≤ 4) (aff : (AffineHull.equations (ns,positive)).Holds (bit p)) :
    ∃ v ∈ ns,(matching ((ns,p,positive),v)).length ≤ 2 := by
  obtain ⟨u,odd,values⟩ := (AffineHull.equations_exact (ns,positive) _).mp aff
  have sub := Small.selection_sublist positive u
  rcases Small.odd_small (sub.length_le.trans cap) odd with ⟨x,single⟩ | ⟨x,y,z,triple⟩
  · have used : x ∈ positive := sub.subset (by simp [single])
    have equal : p = x := stamped_eq form (stamped x used) fun v hv => by
      simpa [single,blend] using values v hv
    exact (missing (equal ▸ used)).elim
  · have used : x ∈ positive := sub.subset (by simp [triple])
    obtain ⟨v,different⟩ := difference_exists form (stamped x used) (fun eq => missing (eq ▸ used))
    obtain ⟨hv,diff⟩ := difference_some different
    let test := fun t => agrees (t,p,v)
    have xFalse : test x = false := by simpa [test,agrees] using diff
    have value : bit p v = bit x v + (bit y v + bit z v) := by
      simpa [triple,blend] using values v hv
    have two : 2 ≤ ((AffineHull.selection positive u).filter fun t => !test t).length := by
      rw [triple]
      rcases Small.xor_matches _ _ _ _ value with h | h | h | h
      · exact (diff h.1.symm).elim
      · exact (diff h.1.symm).elim
      · have yt : test y = true := by simpa [test,agrees] using h.1.symm
        have zf : test z = false := by simpa [test,agrees] using h.2.2
        simp [xFalse,yt,zf]
      · have yf : test y = false := by simpa [test,agrees] using h.2.2
        have zt : test z = true := by simpa [test,agrees] using h.1.symm
        simp [xFalse,yf,zt]
    have larger := (sub.filter (fun t => !test t)).length_le
    have sum := partition_length test positive
    refine ⟨v,hv,?_⟩
    change (positive.filter test).length ≤ 2
    omega

private theorem matches_two {ns : Names} {p : Pins} {positive : Phases} {v : Nat}
    (form : Stamped ns p) (stamped : ∀ t ∈ positive,Stamped ns t) (missing : p ∉ positive)
    (binary : accepts (hull ns positive) p = true) (hv : v ∈ ns)
    (small : (matching ((ns,p,positive),v)).length ≤ 2) :
    (matching ((ns,p,positive),v)).length = 2 := by
  cases h : matching ((ns,p,positive),v) with
  | nil =>
    obtain ⟨t,used,same,_⟩ := pair_supported stamped form binary hv hv
    have yes : t ∈ matching ((ns,p,positive),v) := mem_matching.mpr ⟨used,same⟩
    rw [h] at yes
    exact (List.not_mem_nil yes).elim
  | cons x tail =>
    cases tail with
    | nil =>
      have used : x ∈ positive := (mem_matching.mp (h ▸ List.mem_singleton_self x)).1
      obtain ⟨w,diff⟩ := difference_exists form (stamped x used) (fun eq => missing (eq ▸ used))
      obtain ⟨hw,different⟩ := difference_some diff
      obtain ⟨t,ht,tv,tw⟩ := pair_supported stamped form binary hv hw
      have yes : t ∈ matching ((ns,p,positive),v) := mem_matching.mpr ⟨ht,tv⟩
      rw [h] at yes
      exact (different (List.mem_singleton.mp yes ▸ tw)).elim
    | cons y rest =>
      have count : rest.length = 0 := by rw [h] at small; simp only [List.length_cons] at small; omega
      simp [List.length_eq_zero_iff.mp count]

private theorem xor_diff_left {a b x y : Bool} (diff : x ≠ a) (same : y = b) : x + y ≠ a + b := by
  subst y
  revert diff
  cases a <;> cases b <;> cases x <;> decide

theorem cut_complete {ns : Names} {p : Pins} {positive : Phases}
    (form : Stamped ns p) (stamped : ∀ t ∈ positive,Stamped ns t) (missing : p ∉ positive)
    (cap : positive.length ≤ 4) (admitted : Admits (candidates (ns,positive)) p) :
    (cut (ns,p,positive)).isSome = true := by
  obtain ⟨aff,binary⟩ := admitted
  obtain ⟨v,hv,small⟩ := match_at_most_two form stamped missing cap aff
  have ready : (pivot (ns,p,positive)).isSome := List.find?_isSome.mpr
    ⟨v,hv,beq_iff_eq.mpr (matches_two form stamped missing binary hv small)⟩
  obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp ready
  have hv : v ∈ ns := List.mem_of_find?_eq_some found
  let near := matching ((ns,p,positive),v)
  have checked : (near.length == 2) = true :=
    List.find?_some (p := fun x => (matching ((ns,p,positive),x)).length == 2) found
  have len : near.length = 2 := beq_iff_eq.mp checked
  let x := near[0]'(by omega)
  let y := near[1]'(by omega)
  have pair : near = [x,y] := List.eq_getElem_of_length_eq_two near len
  have hx : x ∈ positive := (mem_matching.mp (show x ∈ near by rw [pair]; simp)).1
  have hy : y ∈ positive := (mem_matching.mp (show y ∈ near by rw [pair]; simp)).1
  obtain ⟨w,left⟩ := difference_exists form (stamped x hx) (fun eq => missing (eq ▸ hx))
  obtain ⟨z,right⟩ := difference_exists form (stamped y hy) (fun eq => missing (eq ▸ hy))
  obtain ⟨hw,xw⟩ := difference_some left
  obtain ⟨hz,yz⟩ := difference_some right
  have supported (u : Nat) (hu : u ∈ ns) : bit x u = bit p u ∨ bit y u = bit p u := by
    obtain ⟨t,ht,tv,tu⟩ := pair_supported stamped form binary hv hu
    have listed : t ∈ near := mem_matching.mpr ⟨ht,tv⟩
    rw [pair] at listed
    rcases List.mem_cons.mp listed with rfl | last
    · exact .inl tu
    · exact .inr (List.mem_singleton.mp last ▸ tu)
  have yw := (supported w hw).resolve_left xw
  have xz := (supported z hz).resolve_right yz
  have hits : positive.all (fun t => separates (p,(v,w,z),t)) = true := by
    apply List.all_eq_true.mpr
    intro t used
    by_cases same : bit t v = bit p v
    · have listed : t ∈ near := mem_matching.mpr ⟨used,same⟩
      have apart : parity (t,w,z) ≠ parity (p,w,z) := by
        rw [pair] at listed
        rcases List.mem_cons.mp listed with rfl | last
        · exact xor_diff_left xw xz
        · obtain rfl := List.mem_singleton.mp last
          simpa [parity,add_comm] using xor_diff_left yz yw
      simpa [separates,agrees,same] using apart
    · simp [separates,agrees,same]
  have armsFound : arms ((ns,p,positive),v) = some (v,w,z) := by
    unfold arms
    change ((difference (ns,near.headD [],p)).bind fun w =>
      (difference (ns,near.tail.headD [],p)).map fun z => (v,w,z)) = _
    rw [pair]
    simp only [List.headD_cons,List.tail_cons,left,right,Option.bind_some,Option.map_some]
  simp [cut,found,armsFound,hits]

theorem cut_sound {ns : Names} {p : Pins} {positive : Phases} {c : Cut}
    (found : cut (ns,p,positive) = some c) :
    c.1 ∈ ns ∧ c.2.1 ∈ ns ∧ c.2.2 ∈ ns ∧ ∀ t ∈ positive,separates (p,c,t) = true := by
  obtain ⟨v,picked,rest⟩ := Option.bind_eq_some_iff.mp found
  have hv : v ∈ ns := List.mem_of_find?_eq_some picked
  cases ar : arms ((ns,p,positive),v) with
  | none => simp [ar] at rest
  | some q =>
    rw [ar] at rest
    have same : q = c := by
      by_cases h : positive.all (fun t => separates (p,q,t)) = true
      · simpa [Option.filter,h] using rest
      · simp [Option.filter,h] at rest
    subst q
    have ok : positive.all (fun t => separates (p,c,t)) = true := by
      by_contra h
      simp [Option.filter,h] at rest
    obtain ⟨w,first,other⟩ := Option.bind_eq_some_iff.mp ar
    obtain ⟨z,second,equal⟩ := Option.map_eq_some_iff.mp other
    subst c
    exact ⟨hv,(difference_some first).1,(difference_some second).1,List.all_eq_true.mp ok⟩

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut
