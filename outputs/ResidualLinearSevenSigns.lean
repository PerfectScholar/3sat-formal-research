import ResidualLinearSevenDiagrams

namespace CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams

def SignedLive (d : List Nat) : Prop := ∀ signs : Nat → Nat → Bool,
  ∃ a : Nat → Bool, ∀ r ∈ d, ∃ v ∈ names r, a v = signs r v

private def earlier (d : List Nat) (r v : Nat) : Bool :=
  (d.takeWhile (· != r)).any fun row => row.testBit v

private theorem first_use {d : List Nat} {r v : Nat} (inD : r ∈ d) (used : r.testBit v = true)
    (first : earlier d r v = false) : d.find? (fun m => m.testBit v) = some r := by
  induction d with
  | nil => exact (List.not_mem_nil inD).elim
  | cons head tail ih =>
    by_cases same : head = r
    · subst head
      simp [used]
    · have tailMem : r ∈ tail := (List.mem_cons.mp inD).resolve_left (fun eq => same eq.symm)
      have skipped : head.testBit v = false ∧ earlier tail r v = false := by
        simpa [earlier,List.takeWhile_cons,same,List.any_cons,Bool.or_eq_false_iff] using first
      simpa [List.find?_cons,skipped.1] using ih tailMem skipped.2

private def options (d : List Nat) (r : Nat) : List Nat :=
  ((names r).filter (earlier d r)).sublists.map encode

private def cube (m wrong : Nat) : Nat := encode ((List.range 64).filter fun a => (a &&& m) == wrong)

private theorem cube_bit (m wrong j : Nat) : (cube m wrong).testBit j = true ↔ j < 64 ∧ j &&& m = wrong := by
  rw [cube,encode_bit]
  simp

private def full : Nat := 18446744073709551615

private theorem full_bit (v : Nat) : full.testBit v = true ↔ v < 64 := by
  have eq : full = encode (List.range 64) := by decide +kernel
  rw [eq,encode_bit,List.mem_range]

private def cover (d : List Nat) (wrong : Nat → Nat) : Nat :=
  d.foldr (fun r seen => cube r (wrong r) ||| seen) 0

private theorem cover_bit {d : List Nat} {wrong : Nat → Nat} {j : Nat} :
    (cover d wrong).testBit j = true ↔ ∃ r ∈ d, j < 64 ∧ (j &&& r) = wrong r := by
  induction d with
  | nil => simp [cover]
  | cons r rs ih =>
    change (cube r (wrong r) ||| cover rs wrong).testBit j = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,cube_bit,ih,List.mem_cons]
    constructor
    · rintro (one | ⟨w,hw,rest⟩)
      · exact ⟨r,.inl rfl,one⟩
      · exact ⟨w,.inr hw,rest⟩
    · rintro ⟨w,same | here,h⟩
      · exact .inl (same ▸ h)
      · exact .inr ⟨w,here,h⟩

private def sweep : List (List Nat) → Nat → Bool
  | [], seen => seen != full
  | next :: tail, seen => next.all fun c => sweep tail (seen ||| c)

private def prepare (d rs : List Nat) : List (List Nat) :=
  rs.map fun m => (options d m).map (cube m)

/-- Check the possible sign configurations of a support diagram, fixing each variable's first sign. -/
def checks (d : List Nat) : Bool := sweep (prepare d d) 0

private theorem sweep_sound {d rs : List Nat} {wrong : Nat → Nat} (listed : ∀ r ∈ rs, wrong r ∈ options d r)
    {seen : Nat} (check : sweep (prepare d rs) seen = true) : seen ||| cover rs wrong ≠ full := by
  induction rs generalizing seen with
  | nil => simpa only [prepare,List.map_nil,sweep,cover,List.foldr_nil,Nat.or_zero,bne_iff_ne] using check
  | cons r rs ih =>
    have head : cube r (wrong r) ∈ (options d r).map (cube r) := List.mem_map_of_mem (listed r List.mem_cons_self)
    have more : sweep (prepare d rs) (seen ||| cube r (wrong r)) = true := List.all_eq_true.mp check _ head
    have target := ih (fun s hs => listed s (List.mem_cons_of_mem _ hs)) more
    simpa only [cover,List.foldr_cons,Nat.or_assoc] using target

private theorem unchecked_bit {d : List Nat} {wrong : Nat → Nat} (neq : cover d wrong ≠ full) :
    ∃ j < 64, (cover d wrong).testBit j = false := by
  by_contra no
  apply neq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases range : j < 64
  · have trueVal : (cover d wrong).testBit j = true := Bool.eq_true_of_not_eq_false fun misses => no ⟨j,range,misses⟩
    exact trueVal.trans ((full_bit _).mpr range).symm
  · have coverOff : (cover d wrong).testBit j = false := Bool.eq_false_iff.mpr fun h =>
      let ⟨_,_,inside,_⟩ := cover_bit.mp h
      range inside
    exact coverOff.trans (Bool.eq_false_iff.mpr (fun h => range ((full_bit _).mp h))).symm

private theorem translate_wrong (x y z : Bool) (off : (x != y) ≠ z) : x = ((!z) != y) := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem signed_from_check {d : List Nat} (checked : checks d = true) : SignedLive d := by
  intro sign
  let bias (v : Nat) : Bool := !(sign ((d.find? fun m => m.testBit v).getD 0) v)
  let wrong (r : Nat) := encode ((names r).filter fun v => (!sign r v) != bias v)
  have listed (r : Nat) (hr : r ∈ d) : wrong r ∈ options d r := by
    let opts := (names r).filter fun v => (!sign r v) != bias v
    have allowed (v : Nat) (inside : v ∈ opts) : earlier d r v = true := by
      obtain ⟨named,needed⟩ := List.mem_filter.mp inside
      apply Bool.eq_true_of_not_eq_false
      intro first
      have found := first_use hr (mem_names.mp named).2 first
      simp [bias,found] at needed
    have sub : opts.Sublist ((names r).filter (earlier d r)) := by
      have kept : opts.filter (earlier d r) = opts := List.filter_eq_self.mpr allowed
      have before : opts.Sublist (names r) := List.filter_sublist
      rw [← kept]
      exact before.filter (earlier d r)
    exact List.mem_map_of_mem (List.mem_sublists.mpr sub)
  have notFull : cover d wrong ≠ full := by
    simpa only [Nat.zero_or] using sweep_sound listed checked
  obtain ⟨j,hj,alive⟩ := unchecked_bit notFull
  refine ⟨fun v => j.testBit v != bias v,fun r hr => ?_⟩
  by_contra fails
  have compatible : j &&& r = wrong r := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.testBit_and]
    have mark : (wrong r).testBit v = true ↔ v ∈ names r ∧ (!sign r v) != bias v := by
      change (encode ((names r).filter fun j => (!sign r j) != bias j)).testBit v = true ↔ _
      rw [encode_bit,List.mem_filter]
    by_cases inside : v ∈ names r
    · have bit := (mem_names.mp inside).2
      have wrongVal : (j.testBit v != bias v) ≠ sign r v := fun h => fails ⟨v,inside,h⟩
      have same := translate_wrong _ _ _ wrongVal
      rw [bit,Bool.and_true,same]
      exact Bool.eq_iff_iff.mpr (by simpa only [inside,true_and] using mark.symm)
    · have missing : (wrong r).testBit v = false := Bool.eq_false_iff.mpr fun yes => inside ((mark.mp yes).1)
      rw [missing]
      by_cases low : v < 6
      · have off : r.testBit v = false := Bool.eq_false_iff.mpr fun yes => inside (mem_names.mpr ⟨low,yes⟩)
        simp [off]
      · have off : j.testBit v = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hj
          (show 2^6 ≤ 2^v from Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt low)))
        simp [off]
  exact Bool.false_ne_true (alive.symm.trans (cover_bit.mpr ⟨r,hr,hj,compatible⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 26000000 in
theorem diagrams_signed : ∀ d ∈ diagrams, SignedLive d := by
  have certified : diagrams.all checks = true := by decide +kernel
  exact fun d used => signed_from_check (List.all_eq_true.mp certified d used)

private def permute (p : List Nat) (v : Nat) : Nat := if v < 6 then p[v]?.getD 0 else v

private theorem permute_range {p : List Nat} (track : p.Perm (List.range 6)) {v : Nat} (low : v < 6) :
    permute p v < 6 := by
  have length : p.length = 6 := by simpa using track.length_eq
  have valid : v < p.length := length.symm ▸ low
  rw [permute,ite_eq_left low,List.getElem?_eq_getElem valid,Option.getD_some]
  exact List.mem_range.mp (track.subset (List.getElem_mem valid))

private theorem permute_injective {p : List Nat} (track : p.Perm (List.range 6)) : Function.Injective (permute p) := by
  intro x y same
  by_cases left : x < 6 <;> by_cases right : y < 6
  · have size : p.length = 6 := by simpa using track.length_eq
    have lx : x < p.length := size.symm ▸ left
    have ly : y < p.length := size.symm ▸ right
    rw [permute,permute,ite_eq_left left,ite_eq_left right,List.getElem?_eq_getElem lx,List.getElem?_eq_getElem ly,
      Option.getD_some,Option.getD_some] at same
    exact (track.nodup_iff.mpr List.nodup_range).getElem_inj_iff.mp same
  · have small := permute_range track left
    rw [same,permute,ite_eq_right right] at small
    contradiction
  · have small := permute_range track right
    rw [← same,permute,ite_eq_right left] at small
    contradiction
  · simpa only [permute,ite_eq_right left,ite_eq_right right] using same

theorem live_after_rename {d p : List Nat} (track : p.Perm (List.range 6)) (live : SignedLive d) :
    SignedLive (d.map (rename p)) := by
  classical
  intro signs
  let undo := Function.invFun (permute p)
  have back := Function.leftInverse_invFun (permute_injective track)
  obtain ⟨b,works⟩ := live (fun r v => signs (rename p r) (permute p v))
  refine ⟨fun v => b (undo v),fun r seen => ?_⟩
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp seen
  obtain ⟨v,hv,on⟩ := works s hs
  have low := (mem_names.mp hv).1
  have renamed : permute p v ∈ names (rename p s) := mem_names.mpr
    ⟨permute_range track low,(encode_bit ..).mpr (List.mem_map.mpr ⟨v,hv,by simp [permute,low]⟩)⟩
  exact ⟨permute p v,renamed,by simpa only [undo,back v] using on⟩

theorem covered_signed {s : Finset Nat} (size : s.card = 7)
    (proper : ∀ r ∈ s,r < 64 ∧ (width r = 2 ∨ width r = 3))
    (pairing : ∀ r ∈ s, ∀ t ∈ s,r ≠ t → width (r &&& t) ≤ 1)
    (few : ∀ v < 6, ((s.filter fun r => width r = 2).filter fun r => r.testBit v).card ≤ 2)
    (low : 1 ≤ (s.filter fun r => width r = 3).card) (high : (s.filter fun r => width r = 3).card ≤ 4) :
    SignedLive s.toList := by
  obtain ⟨d,hd,p,hp,exactly⟩ := covered size proper pairing few low high
  intro signs
  obtain ⟨a,model⟩ := live_after_rename (List.mem_permutations'.mp hp) (diagrams_signed d hd) signs
  exact ⟨a,fun r hr => model r ((exactly r).mp (Finset.mem_toList.mp hr))⟩

end CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams
