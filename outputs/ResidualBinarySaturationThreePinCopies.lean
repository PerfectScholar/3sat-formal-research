import ResidualBinarySaturationThreePinTemplate
import ResidualPolarityChange
import ResidualBinarySaturationThreePinReplayTransport

/-! Eight copies exclude the eight readings of one common triple. Their
private names are disjoint and each source row uses at most one common
name, so gluing the copies creates no Berge triangle. -/
namespace CanonicalResidual.LocalBinary.ThreePin.Example

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
  (replay_sound replay_relabel)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def index (b : Bits) : Nat := 4 * b.1.toNat + 2 * b.2.1.toNat + b.2.2.toNat

private theorem index_injective : Function.Injective index := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

def place (b : Bits) (v : Nat) : Nat := if v < 3 then v else 46 * index b + v

private theorem place_injective (b : Bits) : Function.Injective (place b) := by
  intro x y eq
  by_cases hx : x < 3 <;> by_cases hy : y < 3 <;> simp [place,hx,hy] at eq <;> omega

private def paint (b : Bits) (v : Nat) : Bool :=
  if v = 0 then b.1 else if v = 1 then b.2.1 else if v = 2 then b.2.2 else false

def copy (b : Bits) : CNF Nat := (PolarityChange.formula (paint b) template).relabel (place b)

def board : CNF Nat := readings.flatMap copy

private theorem painted_shape (mask : Nat → Bool) : Padding.Shape (PolarityChange.formula mask template) := by
  constructor
  · constructor
    · intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      rw [PolarityChange.support_row]
      exact ⟨by simpa only [PolarityChange.row,List.length_map] using (template_shape.1.1 a ha).1,
        (template_shape.1.1 a ha).2⟩
    · intro r hr s hs diff
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
      simpa only [PolarityChange.support_row] using template_shape.1.2 a ha b hb (fun eq => diff (congrArg _ eq))
  · intro r hr s hs t ht rs st tr x hx y hy z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    simp only [PolarityChange.support_row] at hx hy hz
    exact template_shape.2 a ha b hb c hc (fun h => rs (congrArg _ h))
      (fun h => st (congrArg _ h)) (fun h => tr (congrArg _ h)) x hx y hy z hz

private theorem copy_shape (b : Bits) : Padding.Shape (copy b) :=
  (painted_shape (paint b)).relabel (place_injective b)

private theorem from_copy {b : Bits} {r : Clause Nat} (hr : r ∈ copy b) :
    ∃ a ∈ template, support r = (support a).image (place b) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact ⟨a,ha,by rw [support_relabel,PolarityChange.support_row]⟩

private theorem template_range {r : Clause Nat} (hr : r ∈ template) {v : Nat} (hv : v ∈ support r) : v < 49 := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp template_marks r hr)).2
  exact of_decide_eq_true (List.all_eq_true.mp h l hl)

private theorem template_pin_unique {r : Clause Nat} (hr : r ∈ template)
    {u v : Nat} (hu : u ∈ support r) (hv : v ∈ support r) (up : u < 3) (vp : v < 3) : u = v := by
  obtain ⟨i,hi,rfl⟩ := support_mem.mp hu
  obtain ⟨j,hj,rfl⟩ := support_mem.mp hv
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp template_marks r hr)).1
  have same := List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj
  simpa [Nat.not_le_of_gt up,Nat.not_le_of_gt vp] using same

private def PinThin (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ ⦃x y : Nat⦄, x ∈ support r → y ∈ support r → x < 3 → y < 3 → x = y

private theorem copy_thin (b : Bits) : PinThin (copy b) := by
  intro r hr x y hx hy xLow yLow
  obtain ⟨a,ha,transport⟩ := from_copy hr
  rw [transport] at hx hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have low (w : Nat) (pin : place b w < 3) : w < 3 := by
    by_contra h
    simp [place,h] at pin
    omega
  exact congrArg (place b) (template_pin_unique ha hu hv (low u xLow) (low v yLow))

private theorem copies_meet_at_pin {a b : Bits} (diff : a ≠ b) {r s : Clause Nat}
    (hr : r ∈ copy a) (hs : s ∈ copy b) {v : Nat} (hv : v ∈ support r ∩ support s) : v < 3 := by
  obtain ⟨r₀,hr₀,supportR⟩ := from_copy hr
  obtain ⟨s₀,hs₀,supportS⟩ := from_copy hs
  rw [Finset.mem_inter,supportR,supportS] at hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv.1
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hv.2
  by_cases xPin : x < 3
  · simp [place,xPin]
  have yNot : ¬ y < 3 := by
    intro pin
    simp [place,pin,xPin] at eq
    omega
  have xMax := template_range hr₀ hx
  have yMax := template_range hs₀ hy
  simp only [place,xPin,yNot,ite_false] at eq
  have indices : index a = index b := by omega
  exact (diff (index_injective indices)).elim

private theorem shape_glue {f g : CNF Nat} (shapeF : Padding.Shape f) (shapeG : Padding.Shape g)
    (thinF : PinThin f) (thinG : PinThin g)
    (shared : ∀ r ∈ f, ∀ s ∈ g, ∀ x ∈ support r ∩ support s, x < 3) :
    Padding.Shape (f ++ g) := by
  have cross (r s : Clause Nat) (hr : r ∈ g) (hs : s ∈ f)
      (x : Nat) (hx : x ∈ support r ∩ support s) : x < 3 :=
    shared s hs r hr x (by simpa only [Finset.inter_comm] using hx)
  have small (r s : Clause Nat) (hr : r ∈ f) (hs : s ∈ g) :
      (support r ∩ support s).card ≤ 1 :=
    Finset.card_le_one_iff.mpr fun hx hy => thinF r hr (Finset.mem_inter.mp hx).1
      (Finset.mem_inter.mp hy).1 (shared r hr s hs _ hx) (shared r hr s hs _ hy)
  constructor
  · constructor
    · intro r hr
      exact (List.mem_append.mp hr).elim (shapeF.1.1 r) (shapeG.1.1 r)
    · intro r hr s hs diff
      rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
      · exact shapeF.1.2 r hr s hs diff
      · exact small r s hr hs
      · simpa only [Finset.inter_comm] using small s r hs hr
      · exact shapeG.1.2 r hr s hs diff
  · intro r hr s hs t ht rs st tr x hx y hy z hz
    have X := Finset.mem_inter.mp hx
    have Y := Finset.mem_inter.mp hy
    have Z := Finset.mem_inter.mp hz
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs <;>
      rcases List.mem_append.mp ht with ht | ht
    · exact shapeF.2 r hr s hs t ht rs st tr x hx y hy z hz
    · exact .inr (.inl (thinG t ht Y.2 Z.1 (shared s hs t ht y hy) (cross t r ht hr z hz)))
    · exact .inl (thinG s hs X.2 Y.1 (shared r hr s hs x hx) (cross s t hs ht y hy))
    · exact .inr (.inr (thinF r hr Z.2 X.1 (cross t r ht hr z hz) (shared r hr s hs x hx)))
    · exact .inr (.inr (thinG r hr Z.2 X.1 (shared t ht r hr z hz) (cross r s hr hs x hx)))
    · exact .inl (thinF s hs X.2 Y.1 (cross r s hr hs x hx) (shared s hs t ht y hy))
    · exact .inr (.inl (thinF t ht Y.2 Z.1 (cross s t hs ht y hy) (shared t ht r hr z hz)))
    · exact shapeG.2 r hr s hs t ht rs st tr x hx y hy z hz

private theorem family_thin (bs : List Bits) : PinThin (bs.flatMap copy) := by
  intro r hr
  obtain ⟨b,_,found⟩ := List.mem_flatMap.mp hr
  exact copy_thin b r found

private theorem family_shape {bs : List Bits} (unique : bs.Nodup) : Padding.Shape (bs.flatMap copy) := by
  induction bs with
  | nil => simp [Padding.Shape,HornPair.LinearThree,NoTriangle]
  | cons b bs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    apply shape_glue (copy_shape b) (ih rest) (copy_thin b) (family_thin bs)
    intro r hr s hs x hx
    obtain ⟨c,active,found⟩ := List.mem_flatMap.mp hs
    exact copies_meet_at_pin (a := b) (b := c) (fun eq => fresh (eq.symm ▸ active)) hr found hx

theorem board_shape : Padding.Shape board := family_shape (by decide : readings.Nodup)

private theorem copy_cofactor (b : Bits) :
    (copy b).restrictList (pins guards b) =
      (template.restrictList (pins guards (false,false,false))).relabel (place b) := by
  obtain ⟨x,y,z⟩ := b
  cases x <;> cases y <;> cases z <;> decide +kernel

private theorem copy_checked (b : Bits) : rejectsOn (copy b) guards b = true := by
  unfold rejectsOn
  rw [copy_cofactor]
  exact replay_sound (replay_relabel (place_injective b) template_replay_zero)

theorem all_branches_refuted (b : Bits) : rejectsOn board guards b = true :=
  rejectsOn_mono (fun _ hr => List.mem_flatMap.mpr ⟨b,readings_complete b,hr⟩) (copy_checked b)

theorem board_rejects_at_guards : rejectsAt board guards = true :=
  (rejectsAt_iff board guards).mpr ⟨by decide,by decide,all_branches_refuted⟩

private theorem guards_listed :
    guards.1 ∈ board.distinctVars ∧ guards.2.1 ∈ board.distinctVars ∧ guards.2.2 ∈ board.distinctVars := by
  decide +kernel

theorem board_rejects : rejects board = true :=
  rejects_of_scope guards_listed.1 guards_listed.2.1 guards_listed.2.2 board_rejects_at_guards

theorem strict_separation :
    CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.run board = none ∧
      run board = some false := by
  exact ⟨TriangleFreeBarrier.triangle_free_unsat_unresolved board_shape (rejects_sound board_rejects),
    by simp [run,board_rejects]⟩

#print axioms board_shape
#print axioms copy_cofactor
#print axioms all_branches_refuted
#print axioms board_rejects_at_guards
#print axioms strict_separation

end CanonicalResidual.LocalBinary.ThreePin.Example
