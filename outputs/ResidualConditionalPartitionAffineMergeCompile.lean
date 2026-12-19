import ResidualConditionalPartitionAffineMerge

namespace CanonicalResidual.ConditionalPartitionParity

open Cslib.Logic.PL

def names (s : Switch) : List Nat :=
  ((s.2.1 ++ s.2.2).map Prod.fst).filter (fun v => v != s.1)

private theorem lookup_none_of_absent {s : Switch} {b : Bool} {u : Nat}
    (ug : u ≠ s.1) (absent : u ∉ names s) : lookup (atPhase s b) u = none := by
  apply List.find?_eq_none.mpr
  intro c seen present
  have eq := beq_iff_eq.mp present
  apply absent
  have more : c ∈ s.2.1 ++ s.2.2 := by
    cases b
    · exact List.mem_append_left _ seen
    · exact List.mem_append_right _ seen
  exact List.mem_filter.mpr ⟨eq ▸ List.mem_map_of_mem more,by simp [ug]⟩

private theorem tag_of_absent {s : Switch} {b : Bool} {u : Nat}
    (ug : u ≠ s.1) (absent : u ∉ names s) : tagAt s b u = (false,u) := by
  simp [tagAt,classAt,signal,lookup_none_of_absent (b := b) ug absent]

theorem tied_different_are_listed {s : Switch} {b : Bool} {u v : Nat}
    (ug : u ≠ s.1) (vg : v ≠ s.1) (apart : u ≠ v) (same : tagAt s b u = tagAt s b v) :
    u ∈ names s ∧ v ∈ names s := by
  have one {u v : Nat} (ug : u ≠ s.1) (apart : u ≠ v) (same : tagAt s b u = tagAt s b v) :
      u ∈ names s := by
    by_contra absent
    have eq := (tag_of_absent (b := b) ug absent).symm.trans same
    cases found : lookup (atPhase s b) v
    · simp [tagAt,classAt,signal,found,apart] at eq
    · simp [tagAt,classAt,signal,found] at eq
  exact ⟨one ug apart same,one vg apart.symm same.symm⟩

def agree (s : Switch) (u v : Nat) : Bool :=
  (tagAt s false u == tagAt s false v) == (tagAt s true u == tagAt s true v)

theorem agree_exact (s : Switch) (u v : Nat) :
    agree s u v = true ↔ (tagAt s false u = tagAt s false v ↔ tagAt s true u = tagAt s true v) := by
  rw [agree,beq_iff_eq,Bool.eq_iff_iff]
  simp only [beq_iff_eq]

def recognize (s : Switch) : Bool :=
  (names s).all fun u => (names s).all fun v => agree s u v

theorem recognize_exact (s : Switch) : recognize s = true ↔ SamePartition s := by
  constructor
  · intro found u v ug vg
    by_cases eq : u = v
    · simp [eq]
    have agreeKnown (on : u ∈ names s ∧ v ∈ names s) :
        tagAt s false u = tagAt s false v ↔ tagAt s true u = tagAt s true v :=
      (agree_exact ..).mp (List.all_eq_true.mp (List.all_eq_true.mp found u on.1) v on.2)
    exact ⟨fun left => (agreeKnown (tied_different_are_listed ug vg eq left)).mp left,
      fun right => (agreeKnown (tied_different_are_listed ug vg eq right)).mpr right⟩
  · intro same
    apply List.all_eq_true.mpr
    intro u hu
    apply List.all_eq_true.mpr
    intro v hv
    exact (agree_exact ..).mpr (same u v
      (by simpa using (List.mem_filter.mp hu).2) (by simpa using (List.mem_filter.mp hv).2))

def leader (s : Switch) (v : Nat) : Nat :=
  ((names s).find? (fun u => tagAt s false u == tagAt s false v)).getD v

private theorem leader_spec {s : Switch} {v : Nat} (used : v ∈ names s) :
    leader s v ∈ names s ∧ tagAt s false (leader s v) = tagAt s false v := by
  unfold leader
  cases h : (names s).find? (fun u => tagAt s false u == tagAt s false v) with
  | none => exact ⟨used,rfl⟩
  | some u =>
    have tie : (tagAt s false u == tagAt s false v) = true :=
      List.find?_some (p := fun w : Nat => tagAt s false w == tagAt s false v) h
    exact ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp tie⟩

private theorem leader_congr {s : Switch} {u v : Nat} (same : tagAt s false u = tagAt s false v)
    (used : u ∈ names s) : leader s u = leader s v := by
  have hit : ((names s).find? (fun w => tagAt s false w == tagAt s false u)) ≠ none := by
    intro none
    have lost := List.find?_eq_none.mp none u used
    simp at lost
  unfold leader
  rw [← same]
  cases h : (names s).find? (fun w => tagAt s false w == tagAt s false u)
  · exact (hit h).elim
  · rfl

def mergeBoard (s : Switch) : Board :=
  (names s).map fun v => liftMask (s,[v,leader s v])

def merge (s : Switch) : Option Board :=
  if recognize s then some (mergeBoard s) else none

private theorem off_guard {s : Switch} {u : Nat} (used : u ∈ names s) : u ≠ s.1 := by
  simpa using (List.mem_filter.mp used).2

private theorem pair_even {s : Switch} {u v : Nat}
    (ug : u ≠ s.1) (vg : v ≠ s.1) (tie : ∀ b,tagAt s b u = tagAt s b v) :
    Balanced s [u,v] := by
  intro b t
  have same : move (atPhase s b) t u = move (atPhase s b) t v := by
    have ugMove : moving (atPhase s b) u = true := by simp [moving,atPhase,ug]
    have vgMove : moving (atPhase s b) v = true := by simp [moving,atPhase,vg]
    unfold move
    rw [ugMove,vgMove]
    exact congrArg (fun k => true && (k == t)) (tie b)
  change move (atPhase s b) t u + (move (atPhase s b) t v + false) = false
  rw [same]
  cases move (atPhase s b) t v <;> decide

private theorem evaluate_lift (s : Switch) (ns : List Nat) (a : Assignment) :
    (liftMask (s,ns)).Holds a ↔ tally ns a = phaseValue s ns (a s.1) := by
  have normalize (bit rhs : Bool) :
      (attach s.1 ns bit rhs).Holds a ↔ ((if bit then a s.1 else false) ^^ tally ns a) = rhs := by
    cases bit
    · change tally ns a = rhs ↔ (false ^^ tally ns a) = rhs
      simp
    · change a s.1 + tally ns a = rhs ↔ (a s.1 ^^ tally ns a) = rhs
      rw [Bool.add_eq_xor]
  unfold liftMask
  rw [normalize]
  cases a s.1 <;> cases phaseValue s ns false <;> cases phaseValue s ns true <;>
    cases tally ns a <;> decide

private theorem evaluate_pair (s : Switch) (u v : Nat) (a : Assignment) :
    (liftMask (s,[u,v])).Holds a ↔
      (a u ^^ a v) = (base (atPhase s (a s.1)) u ^^ base (atPhase s (a s.1)) v) := by
  rw [evaluate_lift]
  simp [tally,phaseValue,Bool.zero_eq_false,Bool.add_eq_xor]

private theorem join_links (x y z d e f : Bool) :
    ((x ^^ z) = (d ^^ f)) → ((y ^^ z) = (e ^^ f)) → ((x ^^ y) = (d ^^ e)) := by
  cases x <;> cases y <;> cases z <;> cases d <;> cases e <;> cases f <;> decide

theorem mergeBoard_exact {s : Switch} (same : SamePartition s) (a : Assignment) :
    (mergeBoard s).Holds a ↔ Admits s a := by
  constructor
  · intro holds
    apply admitted_phase.mpr
    refine (phase_exact ..).mpr ⟨rfl,fun u v ug vg tied => ?_⟩
    by_cases eq : u = v
    · subst v
      cases a u <;> cases base (atPhase s (a s.1)) u <;> decide
    obtain ⟨usedU,usedV⟩ := tied_different_are_listed ug vg eq tied
    have sameZero : tagAt s false u = tagAt s false v := by
      cases pin : a s.1
      · simpa only [pin] using tied
      · exact (same u v ug vg).mpr (by simpa only [pin] using tied)
    have one := (evaluate_pair s u (leader s u) a).mp (holds _ (List.mem_map_of_mem usedU))
    have two := (evaluate_pair s v (leader s v) a).mp (holds _ (List.mem_map_of_mem usedV))
    rw [← leader_congr sameZero usedU] at two
    exact join_links _ _ _ _ _ _ one two
  · rintro ⟨b,bits,rfl⟩ r used
    obtain ⟨v,listed,rfl⟩ := List.mem_map.mp used
    have vg := off_guard listed
    obtain ⟨leaderUsed,head⟩ := leader_spec listed
    have lg := off_guard leaderUsed
    have even := pair_even vg lg (fun phase => by
      cases phase
      · exact head.symm
      · exact (same v (leader s v) vg lg).mp head.symm)
    exact (check_exact ..).mp ((liftMask_exact ..).mpr even) b bits

theorem mergeBoard_size (s : Switch) : (mergeBoard s).length ≤ s.2.1.length + s.2.2.length := by
  unfold mergeBoard names
  simp only [List.length_map]
  exact (List.length_filter_le ..).trans (by simp)

theorem mergeBoard_width {s : Switch} {r : Row} (used : r ∈ mergeBoard s) : r.vars.length ≤ 3 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  simp only [liftMask,attach]
  split <;> simp

theorem merge_exact {s : Switch} {F : Board} (hit : merge s = some F) (a : Assignment) :
    F.Holds a ↔ Admits s a := by
  unfold merge at hit
  split at hit
  · rename_i same
    obtain rfl := Option.some.inj hit
    exact mergeBoard_exact ((recognize_exact s).mp same) a
  · cases hit

theorem affine_representable_iff (s : Switch) :
    (∃ F : Board,∀ a,F.Holds a ↔ Admits s a) ↔ SamePartition s := by
  classical
  refine ⟨fun ⟨F,exactly⟩ => ?_,fun same => ⟨mergeBoard s,mergeBoard_exact same⟩⟩
  by_contra different
  obtain ⟨a,outside,every⟩ := differing_partitions_escape different
  exact outside ((exactly a).mp (every F (fun w hw => (exactly w).mpr hw)))

open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open CanonicalResidual.OppositeBinaryBalance.Feedback (snapshot)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull (common common_exact)

theorem compiled_hull_exact_iff (q : Query) (s : Switch)
    (chartModels : ∀ (b : Bool) (a : Assignment),
      (snapshot (slice q s.1 b)).1.Holds a ↔ InPhase s b a) :
    (∀ a : Assignment,(common (q,s.1)).Holds a ↔ Admits s a) ↔ SamePartition s := by
  refine ⟨fun exactModels => (affine_representable_iff s).mp ⟨_,exactModels⟩,fun stable a => ?_⟩
  have keep : Nested (mergeBoard s) (common (q,s.1)) := by
    apply (common_exact q s.1 (mergeBoard s)).mpr
    exact ⟨fun w on => (mergeBoard_exact stable w).mpr ⟨false,(chartModels false w).mp on⟩,
      fun w on => (mergeBoard_exact stable w).mpr ⟨true,(chartModels true w).mp on⟩⟩
  have includeBoth := (common_exact q s.1 (common (q,s.1))).mp (fun _ on => on)
  refine ⟨fun on => (mergeBoard_exact stable a).mp (keep a on),?_⟩
  rintro ⟨b,pin⟩
  cases b
  · exact includeBoth.1 a ((chartModels false a).mpr pin)
  · exact includeBoth.2 a ((chartModels true a).mpr pin)

end CanonicalResidual.ConditionalPartitionParity
