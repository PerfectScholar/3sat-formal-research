import ResidualHornPairLinearBarrier

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL DistinctSupports
open ParityReach (Edge)

def detectsAt (depth : Nat) (f : CNF Nat) (e : Edge) : Bool :=
  Probe.scan depth (badPhase f e false) && Probe.scan depth (badPhase f e true)

def evidenceAt (depth : Nat) (f : CNF Nat) : List Edge :=
  (pairs f.distinctVars).filter (detectsAt depth f)

theorem detectsAt_sound {depth : Nat} {f : CNF Nat} {e : Edge} (hit : detectsAt depth f e = true)
    {a : Nat → Bool} (model : f.eval a = true) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  apply sound_of_refuted_phases _ model
  intro phase
  cases phase
  · exact Probe.scan_sound (Bool.and_eq_true_iff.mp hit).1
  · exact Probe.scan_sound (Bool.and_eq_true_iff.mp hit).2

theorem depth_monotone {d k : Nat} {f : CNF Nat} {e : Edge}
    (within : d ≤ k) (hit : detectsAt d f e = true) :
    detectsAt k f e = true := by
  obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp hit
  exact Bool.and_eq_true_iff.mpr
    ⟨Probe.trace_scan _ _ ((Probe.scan_trace _ _ low).increase within),
     Probe.trace_scan _ _ ((Probe.scan_trace _ _ high).increase within)⟩

def binarySign (f : CNF Nat) (v : Nat) (bit : Bool) : Bool :=
  f.any fun r => decide (r.length = 2) && (r.contains (v,bit) && !r.contains (v,!bit))

def mixedBinary (f : CNF Nat) (v : Nat) : Bool :=
  binarySign f v false && binarySign f v true

def splitCandidates (f : CNF Nat) : List Nat :=
  f.distinctVars.filter (mixedBinary f)

def scanOne (f : CNF Nat) : Bool :=
  let g := f.unitPropagate
  Probe.emptyRow g || (splitCandidates g).any fun v =>
    Probe.scan 0 (g.restrict v false) && Probe.scan 0 (g.restrict v true)

def UniqueLits (f : CNF Nat) : Prop := ∀ r ∈ f, r.Nodup

theorem UniqueLits.restrict {f : CNF Nat} (shape : UniqueLits f) (v : Nat) (bit : Bool) :
    UniqueLits (f.restrict v bit) := by
  intro r hr
  obtain ⟨q,hq,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (shape q hq).filter _

theorem UniqueLits.unitPropagate {f : CNF Nat} (shape : UniqueLits f) :
    UniqueLits f.unitPropagate := by
  rw [CNF.unitPropagate_eq_restrictList]
  generalize f.unitTrail = trail
  induction trail generalizing f with
  | nil => exact shape
  | cons l ls ih =>
    rw [CNF.restrictList_cons]
    exact ih (shape.restrict l.1 l.2)

theorem unique_clean (f : CNF Nat) : UniqueLits (clean f) := by
  intro r hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  exact List.nodup_dedup q

theorem linear_unique {f : CNF Nat} (shape : LinearThree f) : UniqueLits f := by
  intro r hr
  apply List.Nodup.of_map (f := Prod.fst)
  have same : (support r).card = (r.map Prod.fst).length := by
    rw [List.length_map,(shape.1 r hr).1,(shape.1 r hr).2]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp same

private theorem scan_zero_has_short {f : CNF Nat} (h : Probe.scan 0 f = true) :
    ∃ r ∈ f, r.length ≤ 1 := by
  have trace := Probe.scan_trace 0 f h
  cases trace with
  | empty hit => exact ⟨[],hit,by decide⟩
  | unit l hit _ => exact ⟨[l],hit,by simp⟩

theorem binarySign_iff {f : CNF Nat} {v : Nat} {b : Bool} :
    binarySign f v b = true ↔ ∃ r ∈ f, r.length = 2 ∧ (v,b) ∈ r ∧ (v,!b) ∉ r := by
  simp only [binarySign,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    Bool.not_eq_true']
  constructor
  · rintro ⟨r,hr,w,yes,no⟩
    exact ⟨r,hr,w,yes,fun found => (Bool.eq_false_iff.mp no) (List.contains_iff_mem.mpr found)⟩
  · rintro ⟨r,hr,w,yes,no⟩
    exact ⟨r,hr,w,yes,Bool.eq_false_iff.mpr (fun found => no (List.contains_iff_mem.mp found))⟩

private theorem erase_literal {r : Clause Nat} (unique : r.Nodup) (l : Literal Nat) :
    r.erase l = r.filter (fun x => decide (x ≠ l)) := by
  rw [unique.erase_eq_filter]
  apply List.filter_congr
  intro x _
  change (!(x == l)) = decide (x ≠ l)
  have same : (x == l) = decide (x = l) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  simp [same]

private theorem binary_of_short {g : CNF Nat} (shape : UniqueLits g)
    (wide : ∀ r ∈ g, 2 ≤ r.length) {v : Nat} {b : Bool} {short : Clause Nat}
    (hshort : short ∈ g.restrict v b) (len : short.length ≤ 1) :
    binarySign g v (!b) = true := by
  obtain ⟨r,hr,absent,rfl⟩ := CNF.mem_restrict.mp hshort
  have lower := wide r hr
  have dropped : (v,!b) ∈ r := by
    by_contra no
    have stays : (r.filter (fun x => decide (x ≠ (v,!b)))) = r :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (fun eq => no (eq ▸ hx))
    rw [stays] at len
    omega
  rw [← erase_literal (shape r hr),List.length_erase_of_mem dropped] at len
  exact binarySign_iff.mpr ⟨r,hr,by omega,dropped,by simpa using absent⟩

theorem split_creates_unit_iff {g : CNF Nat} (shape : UniqueLits g)
    (wide : ∀ r ∈ g, 2 ≤ r.length) (v : Nat) (b : Bool) :
    binarySign g v (!b) = true ↔ ∃ l : Literal Nat, [l] ∈ g.restrict v b := by
  constructor
  · intro hit
    obtain ⟨r,hr,arity,dropped,absent⟩ := binarySign_iff.mp hit
    have len : (r.erase (v,!b)).length = 1 := by
      rw [List.length_erase_of_mem dropped,arity]
    obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp len
    refine ⟨l,CNF.mem_restrict.mpr ⟨r,hr,by simpa using absent,?_⟩⟩
    exact (erase_literal (shape r hr) _).symm.trans eq
  · rintro ⟨l,hl⟩
    exact binary_of_short shape wide hl (by simp)

theorem split_needs_binary {g : CNF Nat} (shape : UniqueLits g)
    (wide : ∀ r ∈ g, 2 ≤ r.length) {v : Nat} {b : Bool}
    (refutes : Probe.scan 0 (g.restrict v b) = true) : binarySign g v (!b) = true := by
  obtain ⟨short,hshort,len⟩ := scan_zero_has_short refutes
  exact binary_of_short shape wide hshort len

private theorem removed_pin {r q : Clause Nat} {assigned : Finset Nat}
    (before : r.length = 3) (after : q.length = 2)
    (eq : q = r.filter (fun l => decide (l.1 ∉ assigned))) :
    ∃ u ∈ assigned, u ∈ support r := by
  by_contra none
  have same : r.filter (fun l => decide (l.1 ∉ assigned)) = r := by
    apply List.filter_eq_self.mpr
    intro l hl
    exact decide_eq_true (fun seen => none ⟨l.1,seen,support_mem.mpr ⟨l,hl,rfl⟩⟩)
  rw [eq,same,before] at after
  omega

theorem mixed_binary_sources {f : CNF Nat} (shape : LinearThree f) (pins : List (Literal Nat))
    (v : Nat) (hit : mixedBinary (f.restrictList pins) v = true) :
    let assigned := (pins.map Prod.fst).toFinset
    ∃ r ∈ f, ∃ q ∈ f, ∃ u ∈ assigned, ∃ w ∈ assigned,
      u ≠ w ∧ u ∈ support r ∧ w ∈ support q ∧ (v,false) ∈ r ∧ (v,true) ∈ q := by
  intro assigned
  obtain ⟨negative,positive⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨rn,hn,wn,vn,notPos⟩ := binarySign_iff.mp negative
  obtain ⟨rp,hp,wp,vp,_⟩ := binarySign_iff.mp positive
  obtain ⟨r,hr,fromN⟩ := restrictList_view hn
  obtain ⟨q,hq,fromP⟩ := restrictList_view hp
  have distinct : r ≠ q := by
    intro same
    subst q
    exact notPos ((fromP.trans fromN.symm) ▸ vp)
  obtain ⟨u,hu,ur⟩ := removed_pin (shape.1 r hr).1 wn fromN
  obtain ⟨w,hw,wq⟩ := removed_pin (shape.1 q hq).1 wp fromP
  have memberR := List.mem_filter.mp (fromN ▸ vn)
  have memberQ := List.mem_filter.mp (fromP ▸ vp)
  have off : v ∉ assigned := of_decide_eq_true memberR.2
  have different : u ≠ w := by
    intro same
    subst w
    have pv : v ∈ support r ∩ support q := Finset.mem_inter.mpr
      ⟨support_mem.mpr ⟨_,memberR.1,rfl⟩,support_mem.mpr ⟨_,memberQ.1,rfl⟩⟩
    have pu := Finset.mem_inter.mpr ⟨ur,wq⟩
    have ne : v ≠ u := fun eq => off (eq.symm ▸ hu)
    have big := Finset.one_lt_card.mpr ⟨v,pv,u,pu,ne⟩
    have small := shape.2 r hr q hq distinct
    omega
  exact ⟨r,hr,q,hq,u,hu,w,hw,different,ur,wq,memberR.1,memberQ.1⟩

private theorem unit_wide {f : CNF Nat} (none : Probe.emptyRow f.unitPropagate ≠ true) :
    ∀ r ∈ f.unitPropagate, 2 ≤ r.length := by
  intro r hr
  have one := CNF.findUnit?_eq_none_iff.mp (CNF.findUnit?_unitPropagate f) r hr
  have zero : r.length ≠ 0 := by
    intro empty
    rw [List.length_eq_zero_iff.mp empty] at hr
    exact none ((Probe.emptyRow_iff _).mpr hr)
  omega

theorem scanOne_implies {f : CNF Nat} (h : scanOne f = true) : Probe.scan 1 f = true := by
  simp only [scanOne,Probe.scan,Bool.or_eq_true,splitCandidates,List.any_eq_true,List.mem_filter,
    Bool.and_eq_true] at h ⊢
  rcases h with empty | ⟨v,⟨hv,_⟩,lo,hi⟩
  · exact Or.inl empty
  · exact Or.inr ⟨v,hv,lo,hi⟩

theorem scanOne_eq {f : CNF Nat} (shape : UniqueLits f) : scanOne f = Probe.scan 1 f := by
  let g := f.unitPropagate
  change (Probe.emptyRow g || (splitCandidates g).any (fun v =>
    Probe.scan 0 (g.restrict v false) && Probe.scan 0 (g.restrict v true))) =
    (Probe.emptyRow g || g.distinctVars.any (fun v =>
      Probe.scan 0 (g.restrict v false) && Probe.scan 0 (g.restrict v true)))
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,splitCandidates,List.any_eq_true,List.mem_filter,Bool.and_eq_true]
  constructor
  · rintro (empty | ⟨v,⟨hv,_⟩,lo,hi⟩)
    · exact Or.inl empty
    · exact Or.inr ⟨v,hv,lo,hi⟩
  · rintro (empty | ⟨v,hv,lo,hi⟩)
    · exact Or.inl empty
    · by_cases empty : Probe.emptyRow g = true
      · exact Or.inl empty
      · have wide := unit_wide empty
        have low := split_needs_binary shape.unitPropagate wide hi
        have high := split_needs_binary shape.unitPropagate wide lo
        exact Or.inr ⟨v,⟨hv,Bool.and_eq_true_iff.mpr ⟨low,high⟩⟩,lo,hi⟩

theorem scanOne_no_mixed {f : CNF Nat} (shape : UniqueLits f) (noEmpty : [] ∉ f.unitPropagate)
    (noMixed : ∀ v ∈ f.unitPropagate.distinctVars, mixedBinary f.unitPropagate v = false) :
    Probe.scan 1 f = false := by
  rw [← scanOne_eq shape]
  have no : Probe.emptyRow f.unitPropagate = false := Bool.eq_false_iff.mpr
    (fun h => noEmpty ((Probe.emptyRow_iff _).mp h))
  simp only [scanOne,no,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨v,hv,_⟩ := List.any_eq_true.mp hit
  obtain ⟨listed,mixed⟩ := List.mem_filter.mp hv
  rw [noMixed v listed] at mixed
  cases mixed

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.detectsAt_sound
#print axioms CanonicalResidual.HornPair.split_creates_unit_iff
#print axioms CanonicalResidual.HornPair.mixed_binary_sources
#print axioms CanonicalResidual.HornPair.scanOne_eq
#print axioms CanonicalResidual.HornPair.scanOne_no_mixed
