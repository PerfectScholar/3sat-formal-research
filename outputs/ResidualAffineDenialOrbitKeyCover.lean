import ResidualAffineDenialOrbitOrderedOverlapBanks

/-! A compatible-key bucket can cover every point of a cell of a different
relative kernel. Check its multiplicity before forming any cross-cell pairs. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Bits Covered extend worlds mem_worlds nonempty_worlds restrict_world)
open AffineRelativeBasis (holds_append)
open TwoKernels (Input frequency joined marked weight free leftMark rightMark)

set_option maxRecDepth 18500
set_option maxHeartbeats 4050000

def fullKeys (unit atom : Nat) (right : List Word) : List Word :=
  right.dedup.filter fun tag => frequency right tag * atom == unit

def width (p : Input) : Nat := p.2.1.1.length + p.2.2.1.length

def ownMass (p : Input) : Nat := weight (width p) p.1 p.2.1.1

def sharedUnit (p : Input) : Nat := weight (width p) p.1 (p.2.1.1 ++ p.2.2.1)

def leftKey (p : Input) (w : Word) : Word :=
  leftMark p.1 p.2.1.1 p.2.2.1 (free p.1 p.2.1.1 p.2.2.1) w

def eraseWith (p : Input) (tags : List Word × List Word) : Table :=
  let keys := fullKeys (ownMass p) (sharedUnit p) tags.2
  (p.2.1.1,((p.2.1.2.zip tags.1).filter fun iw => !keys.contains iw.2).map Prod.fst)

def erase (p : Input) : Table := eraseWith p (marked p)

theorem filter_zip_map {A B : Type} (ls : List A) (f : A → B) (test : B → Bool) :
    ((ls.zip (ls.map f)).filter (fun p => test p.2)).map Prod.fst =
      ls.filter (fun a => test (f a)) := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.filter_cons]
    split <;> simp [ih]

theorem erase_filter (p : Input) :
    (erase p).2 = p.2.1.2.filter (fun w =>
      !(fullKeys (ownMass p) (sharedUnit p) (marked p).2).contains (leftKey p w)) := by
  unfold erase eraseWith
  exact filter_zip_map p.2.1.2 (leftKey p) (fun tag => !(fullKeys (ownMass p) (sharedUnit p) (marked p).2).contains tag)

theorem erase_sublist (p : Input) : (erase p).2.Sublist p.2.1.2 := by
  rw [erase_filter]
  exact List.filter_sublist

private theorem unit_pos (p : Input) : 0 < ownMass p := Nat.pow_pos (by decide)

private theorem seen_frequency {rs : List Word} {tag : Word} (pos : 0 < frequency rs tag) :
    tag ∈ rs := by
  unfold frequency at pos
  obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp pos
  have eq := List.mem_filter.mp hw
  exact (beq_iff_eq.mp eq.2) ▸ eq.1

theorem fullKeys_exact (p : Input) (tag : Word) :
    tag ∈ fullKeys (ownMass p) (sharedUnit p) (marked p).2 ↔
      frequency (marked p).2 tag * sharedUnit p = ownMass p := by
  simp only [fullKeys,List.mem_filter,List.mem_dedup,beq_iff_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact seen_frequency (Nat.pos_of_mul_pos_right (h.symm ▸ unit_pos p))

private theorem join_one (tag : Word) (rs : List Word) : joined [tag] rs = frequency rs tag := by
  simp [joined,frequency]

theorem key_cover_exact {F : Equations} {t u : Table} {w : Word}
    (nd : u.2.Nodup) (liveWord : w.length = t.1.length ∧ XORSAT.Satisfiable (TwoKernels.leftRegion F t.1 w))
    (widths : ∀ a ∈ u.2, a.length = u.1.length) :
    leftKey (F,(t,u)) w ∈ fullKeys (ownMass (F,(t,u))) (sharedUnit (F,(t,u))) (marked (F,(t,u))).2 ↔
      ∀ a : Assignment, F.Holds a → signature t.1 a = w → signature u.1 a ∈ u.2 := by
  classical
  let all := F ++ (t.1 ++ u.1)
  let s := (XORSAT.labels all).toFinset
  have scope : Covered s all := fun e he v hv =>
    List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  have baseScope : Covered s F := fun e he => scope e (List.mem_append_left _ he)
  have tScope : Covered s t.1 := fun e he =>
    scope e (List.mem_append_right _ (List.mem_append_left _ he))
  have uScope : Covered s u.1 := fun e he =>
    scope e (List.mem_append_right _ (List.mem_append_right _ he))
  let p : Input := (F,(t,u))
  let cap := width p
  let X := TwoKernels.events s F (t.1,[w])
  let Y := TwoKernels.events s F u
  let world := (worlds s F).card
  have live : XORSAT.Satisfiable F := by
    obtain ⟨a,fit⟩ := liveWord.2
    exact ⟨a,((holds_append ..).mp fit).1⟩
  have positive : 0 < world := Finset.card_pos.mpr ((nonempty_worlds baseScope).mpr live)
  have liveSingle : ∀ v ∈ ([w] : List Word), v.length = t.1.length ∧
      XORSAT.Satisfiable (TwoKernels.leftRegion F t.1 v) := by
    intro v hv
    exact (List.mem_singleton.mp hv).symm ▸ liveWord
  have big : 2^cap * X.card = ownMass p * world := by
    have bill := TwoKernels.bank_mass (t := (t.1,[w])) (cap := cap) baseScope tScope
      (by change t.1.length ≤ t.1.length + u.1.length; exact Nat.le_add_right ..) (List.nodup_singleton _) liveSingle
    simpa only [X,ownMass,cap,p,List.length_singleton,Nat.one_mul] using bill
  have overlap : 2^cap * (X ∩ Y).card =
      (frequency (marked p).2 (leftKey p w) * sharedUnit p) * world := by
    have bill := TwoKernels.shared_mass (a := (t.1,[w])) (b := u) (cap := cap)
      le_rfl baseScope tScope uScope (List.nodup_singleton _) nd liveSingle widths
    simpa only [X,Y,p,cap,sharedUnit,marked,leftKey,List.map_cons,List.map_nil,join_one] using bill
  have card_eq :
      frequency (marked p).2 (leftKey p w) * sharedUnit p = ownMass p ↔ (X ∩ Y).card = X.card := by
    constructor
    · intro mass
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 2^cap)
      rw [overlap,big,mass]
    · intro card
      apply Nat.eq_of_mul_eq_mul_right positive
      rw [← overlap,← big,card]
  rw [fullKeys_exact,card_eq]
  have cover_iff : (X ∩ Y).card = X.card ↔ X ⊆ Y := by
    constructor
    · intro equal
      have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := Y)) equal.ge
      exact heq ▸ Finset.inter_subset_right
    · intro cover
      rw [Finset.inter_eq_left.mpr cover]
  rw [cover_iff]
  have showX (z : Bits s) : z ∈ X ↔ z ∈ worlds s F ∧ signature t.1 (extend s z) = w := by
    change z ∈ ((worlds s F).filter fun z => signature t.1 (extend s z) ∈ ([w] : List Word).toFinset) ↔ _
    simp only [Finset.mem_filter,List.mem_toFinset,List.mem_singleton]
  have showY (z : Bits s) : z ∈ Y ↔ z ∈ worlds s F ∧ signature u.1 (extend s z) ∈ u.2 := by
    change z ∈ ((worlds s F).filter fun z => signature u.1 (extend s z) ∈ u.2.toFinset) ↔ _
    simp only [Finset.mem_filter,List.mem_toFinset]
  constructor
  · intro sub a fit own
    let z : Bits s := fun i => a i
    have b : z ∈ worlds s F := restrict_world baseScope fit
    have reads : signature t.1 (extend s z) = w := (TwoKernels.scope_signature tScope a).trans own
    have right := (showY z).mp (sub ((showX z).mpr ⟨b,reads⟩))
    simpa only [z,TwoKernels.scope_signature uScope a] using right.2
  · intro contained z hz
    obtain ⟨fit,aWord⟩ := (showX z).mp hz
    exact (showY z).mpr ⟨fit,contained _ (mem_worlds.mp fit) aWord⟩

theorem erase_models {q : AffineCoverLeaf.Query} {t u : Table}
    (ht : t ∈ OrderedOverlap.compileBanks q) (hu : u ∈ OrderedOverlap.compileBanks q)
    {a : Assignment} (fit : q.1.Holds a) :
    (signature (erase (q.1,(t,u))).1 a ∈ (erase (q.1,(t,u))).2 ∨ signature u.1 a ∈ u.2) ↔
      signature t.1 a ∈ t.2 ∨ signature u.1 a ∈ u.2 := by
  obtain ⟨_,rows⟩ := OrderedOverlap.bank_shape ⟨a,fit⟩ ht
  obtain ⟨nd,sizes⟩ := OrderedOverlap.bank_shape ⟨a,fit⟩ hu
  let p : Input := (q.1,(t,u))
  let keys := fullKeys (ownMass p) (sharedUnit p) (marked p).2
  change (signature t.1 a ∈ (erase p).2 ∨ _) ↔ _
  rw [erase_filter,List.mem_filter]
  change ((signature t.1 a ∈ t.2 ∧ !keys.contains (leftKey p (signature t.1 a)) = true) ∨ _) ↔ _
  constructor
  · exact fun hit => hit.imp And.left id
  · rintro (left | right)
    · by_cases erased : leftKey p (signature t.1 a) ∈ keys
      · exact Or.inr ((key_cover_exact nd (rows _ left) (fun w hw => (sizes w hw).1)).mp erased _ fit rfl)
      · exact Or.inl ⟨left,by simp [erased]⟩
    · exact Or.inr right

#print axioms fullKeys_exact
#print axioms key_cover_exact
#print axioms erase_models
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover
