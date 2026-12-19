import ResidualGuardedParityDelayedSyndromeCNFPeriodReformat

/-! A minimal copy equality board has no remaining descent when all copies have partners. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open AffineRows (Equations Eqn)
open Cofactor (Assignment)
open Cslib.Logic.PL
open Periods (linear)

def RepeatsOutside (f : CNF Nat) : Prop :=
  ∀ p ∈ f.zipIdx, ∀ l ∈ p.1, ∃ q ∈ f.zipIdx, q.2 ≠ p.2 ∧ ∃ r ∈ q.1, r.1 = l.1

private def mask (ns : List Nat) (a : Assignment) : Assignment := fun v => if v ∈ ns then a v else 0

private theorem masked_linear (ns vs : List Nat) (a : Assignment) :
    linear vs (mask ns a) = linear (vs.filter (ns.contains ·)) a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases used : v ∈ ns
    · simpa [linear,mask,used] using congrArg (fun x => a v + x) ih
    · simpa [linear,mask,used] using ih

private theorem copy_zero_holds {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) : G.Holds (fun _ => 0) :=
  (exactCopy _).mpr ⟨fun _ => 0,fun _ _ _ _ => rfl⟩

private theorem rows_rhs_zero {f : CNF Nat} {G : Equations} (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a)
    {e : Eqn} (he : e ∈ G) : e.rhs = 0 := ((copy_zero_holds exactCopy) e he).symm.trans (by simp)

theorem signature_eq_iff_copy_labels {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (ns : List Nat) (a b : Assignment) :
    signature ns G a = signature ns G b ↔
      ∃ source : Assignment, ∀ p ∈ f.zipIdx, ∀ l ∈ p.1,
        (if copy p.2 l.1 ∈ ns then a (copy p.2 l.1) + b (copy p.2 l.1) else 0) = source l.1 := by
  change signature ns G a = signature ns G b ↔ CopyConsistent f (mask ns (Quotient.shift a b))
  rw [← exactCopy]
  simp only [signature,List.map_eq_map_iff,AffineSystem.Holds]
  have parity (x y : Bool) : x = y ↔ x+y = 0 := by cases x <;> cases y <;> decide
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  change value ns e a = value ns e b ↔ linear e.vars (mask ns (Quotient.shift a b)) = e.rhs
  rw [masked_linear,rows_rhs_zero exactCopy he]
  change value ns e a = value ns e b ↔ value ns e (Quotient.shift a b) = 0
  rw [value_shift]
  exact parity _ _

theorem copied_guard_separates {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (repeated : RepeatsOutside f)
    {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) : SeparatesScope G (clauseFactor p) := by
  intro a b values v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  let ns := (clauseFactor p).1
  let update := mask ns (Quotient.shift a b)
  have model : G.Holds update := by
    intro e he
    obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp he
    have row : (e,i) ∈ G.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem inside,eq])
    change linear e.vars (mask ns (Quotient.shift a b)) = e.rhs
    rw [masked_linear]
    change value ns e (Quotient.shift a b) = e.rhs
    rw [value_shift,values _ row,rows_rhs_zero exactCopy he]
    cases value ns e b <;> decide
  obtain ⟨source,consistent⟩ := (exactCopy update).mp model
  obtain ⟨q,hq,other,r,hr,same⟩ := repeated p hp l hl
  have off : copy q.2 r.1 ∉ ns := by
    intro present
    obtain ⟨t,_,eq⟩ := List.mem_map.mp present
    exact other (SignatureImage.coordinate_inj eq).1.symm
  have zero : update (copy q.2 r.1) = 0 := ite_eq_right off
  have each : update (copy p.2 l.1) = update (copy q.2 r.1) :=
    (consistent p hp l hl).trans ((congrArg source same.symm).trans (consistent q hq r hr).symm)
  have inScope : copy p.2 l.1 ∈ ns := List.mem_map_of_mem hl
  have shiftZero : a (copy p.2 l.1) + b (copy p.2 l.1) = 0 :=
    (ite_eq_left inScope).symm.trans (each.trans zero)
  have recover (x y : Bool) : x+y=0 → x=y := by cases x <;> cases y <;> decide
  exact recover _ _ shiftZero

private theorem rigid_without_copies {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (g : Factor)
    (unused : ∀ p ∈ f.zipIdx, ∀ l ∈ p.1, copy p.2 l.1 ∉ g.1)
    (live : ∃ a, Local g a) : Rigid G g := by
  have zeroValue (a : Assignment) (q : Eqn × Nat) (hq : q ∈ G.zipIdx) : value g.1 q.1 a = 0 := by
    let masked := mask g.1 a
    have model : G.Holds masked := (exactCopy masked).mpr ⟨fun _ => 0,fun p hp l hl => ite_eq_right (unused p hp l hl)⟩
    have inGuard := List.fst_mem_of_mem_zipIdx hq
    have eval : linear q.1.vars masked = q.1.rhs := model _ inGuard
    change linear q.1.vars (mask g.1 a) = q.1.rhs at eval
    rw [masked_linear,rows_rhs_zero exactCopy inGuard] at eval
    exact eval
  intro s moves q hq
  obtain ⟨a,model⟩ := live
  obtain ⟨b,_,eq⟩ := moves a model
  have actual := eq q hq
  rw [zeroValue a q hq,zeroValue b q hq,zero_add] at actual
  exact actual.symm

theorem copyBoard_rigid (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (repeated : RepeatsOutside f) (G : Equations) (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) :
    ∀ g ∈ SignatureImage.complete G (encode f).2, Rigid G g := by
  intro g hg
  rcases List.mem_append.mp hg with old | appended
  · rcases List.mem_cons.mp old with rfl | original
    · apply rigid_without_copies exactCopy
      · intro p _ l _ wrong
        obtain ⟨v,_,eq⟩ := List.mem_map.mp wrong
        change 2*v = 2*Nat.pair p.2 l.1+1 at eq
        omega
      · exact ⟨fun _ => 0,[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp original
      obtain ⟨len,_,b,signed⟩ := shape _ (List.fst_mem_of_mem_zipIdx hp)
      exact clause_rigid_of_separates _ p (by intro empty; rw [empty] at len; cases len)
        signed (copied_guard_separates exactCopy repeated hp)
  · obtain rfl := List.mem_singleton.mp appended
    apply rigid_without_copies exactCopy
    · intro p hp l hl wrong
      have original : copy p.2 l.1 ∈ support (encode f).2 := mem_support.mpr
        ⟨clauseFactor p,List.mem_cons_of_mem _ (List.mem_map_of_mem hp),List.mem_map_of_mem hl⟩
      have excluded := (List.mem_filter.mp wrong).2
      have included : (support (encode f).2).contains (copy p.2 l.1) = true := List.contains_iff_mem.mpr original
      simp only [included,Bool.not_true,Bool.false_eq_true] at excluded
    · exact ⟨fun _ => 0,[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩

theorem settle_copyBoard (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (repeated : RepeatsOutside f) (G : Equations) (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a)
    (minimal : RowMinimal G) : settle (G,(encode f).2) = (G,(encode f).2) :=
  settle_of_rigid G (encode f).2 (encode_valid f) (copyBoard_rigid f shape repeated G exactCopy)
    minimal (SignatureImage.compiled_minimal G _ (copy_zero_holds exactCopy))

theorem settle_encoded_row_candidate (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (repeated : RepeatsOutside f) (nonempty : 0 < f.length) :
    let H := checkRows (encode f).1 (encode f).2
    settle (H,(encode f).2) = (H,(encode f).2) := by
  obtain ⟨length,exactCopy⟩ := encoded_checkRows_copy_rank f shape nonempty
  apply settle_copyBoard f shape repeated _ exactCopy
  intro K equivalent
  rw [length]
  exact copyRows_minimal f K (fun a => (equivalent a).trans ((exactCopy a).trans (copyRows_exact f a).symm))

theorem nae_repeatsOutside (edges : NAE.Hypergraph) : RepeatsOutside (NAE.encode edges) := by
  intro p hp l hl
  obtain ⟨e,he,b,fromRow⟩ := NAE.mem_encode.mp (List.fst_mem_of_mem_zipIdx hp)
  have pair : l.1 ∈ e ∧ l.2 = b := NAE.mem_row.mp (fromRow ▸ hl)
  have opposite : NAE.row e (!b) ∈ NAE.encode edges := NAE.mem_encode.mpr ⟨e,he,!b,rfl⟩
  obtain ⟨j,within,atRow⟩ := List.mem_iff_getElem.mp opposite
  have record : (NAE.row e (!b),j) ∈ (NAE.encode edges).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem within,atRow])
  refine ⟨(NAE.row e (!b),j),record,?_,(l.1,!b),NAE.mem_row.mpr ⟨pair.1,rfl⟩,rfl⟩
  intro equal
  have atOriginal := List.mem_zipIdx_iff_getElem?.mp hp
  have atOpposite := List.mem_zipIdx_iff_getElem?.mp record
  change j = p.2 at equal
  change (NAE.encode edges)[j]? = some (NAE.row e (!b)) at atOpposite
  rw [equal,atOriginal] at atOpposite
  have wrong := (NAE.mem_row.mp (Option.some.inj atOpposite ▸ hl)).2
  have contradiction : b = !b := pair.2.symm.trans wrong
  cases b <;> cases contradiction

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.settle_encoded_row_candidate
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_repeatsOutside
