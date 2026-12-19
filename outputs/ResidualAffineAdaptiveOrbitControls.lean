import ResidualAffineAdaptiveOrbitNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineTriangularPivots (append_holds cold_exact models_equal_on_names zero_model)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope Word row row_fails row_scope row_word
  scopeAt wordAt permits_iff)
open AffineClauseVolume (cons_holds Satisfiable)

def left (i : Nat) : Nat := 2*i+1
def right (i : Nat) : Nat := 2*i+2
def port (i : Nat) : Scope := (left i,right i,0)

def low : Word := (false,false,false)
def high : Word := (true,true,false)

def pairRow (i : Nat) : AffineRows.Eqn := ⟨[left i,right i],false⟩
def packet (i : Nat) : CNF Nat := [row (port i) low,row (port i) high]

def frame (n : Nat) : Equations := pin (0,false) :: (List.range n).map pairRow
def body (n : Nat) : CNF Nat := (List.range n).flatMap packet
def family (n : Nat) : Query := (frame n,body n)

theorem frame_exact (n : Nat) (d : Assignment) :
    (frame n).Holds d ↔ d 0 = false ∧ ∀ i < n, d (left i) = d (right i) := by
  have equal (a b : Bool) : a+b=false ↔ a=b := by cases a <;> cases b <;> decide
  rw [frame,cons_holds]
  simp only [AffineSystem.Holds,List.forall_mem_map,List.mem_range,
    pairRow,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,equal]

theorem body_width (n : Nat) : BinaryTorsoPath.TwoCut.ScopedFlips.Width (pad (body n)) := by
  intro c hc
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hc
  obtain ⟨i,_,there⟩ := List.mem_flatMap.mp used
  simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with rfl | rfl <;> rfl

private theorem padded_body (n : Nat) : pad (body n) = body n := by
  have unchanged : ∀ e ∈ body n, padRow e = id e := by
    intro e he
    obtain ⟨i,_,there⟩ := List.mem_flatMap.mp he
    simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at there
    rcases there with rfl | rfl <;> rfl
  simpa only [pad,List.map_id_fun,id_eq] using List.map_congr_left unchanged

private theorem bucket_match {n i : Nat} (hi : i < n) (w : Word) :
    row (port i) w ∈ body n ↔ w = low ∨ w = high := by
  constructor
  · intro member
    obtain ⟨j,_,used⟩ := List.mem_flatMap.mp member
    simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with first | second
    · exact .inl (by simpa only [row_word] using congrArg wordAt first)
    · exact .inr (by simpa only [row_word] using congrArg wordAt second)
  · rintro (rfl | rfl) <;> exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [packet]⟩

private theorem local_stable (w m : Word) (matching : m.1 = m.2.1) (tail : m.2.2 = false) :
    (w = low ∨ w = high) ↔
      (BinaryTorsoPath.TwoCut.ScopedFlips.shift w m = low ∨ BinaryTorsoPath.TwoCut.ScopedFlips.shift w m = high) := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨x,y,z⟩ := m
  change x = y at matching
  change z = false at tail
  subst y z
  cases a <;> cases b <;> cases c <;> cases x <;> decide

private theorem permits_frame {n : Nat} {d : Assignment} (model : (frame n).Holds d) :
    (BinaryTorsoPath.TwoCut.ScopedFlips.compile (pad (body n))).Holds d := by
  rw [padded_body,BinaryTorsoPath.TwoCut.ScopedFlips.compile_exact]
  have h := (frame_exact n d).mp model
  intro s seen
  change s ∈ ((body n).map scopeAt).dedup at seen
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.mem_dedup.mp seen)
  obtain ⟨i,hi,hrow⟩ := List.mem_flatMap.mp hr
  have same : port i = s := by
    simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with rfl | rfl <;> simpa only [row_scope] using eq
  rw [← same]
  apply (permits_iff _ _).mpr
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [BinaryTorsoPath.TwoCut.ScopedFlips.tableAt,
    BinaryTorsoPath.TwoCut.ScopedFlips.bit_tabulate,List.contains_iff_mem,
    bucket_match (List.mem_range.mp hi)]
  exact local_stable w (BinaryTorsoPath.TwoCut.ScopedFlips.restrict (port i) d) (h.2 i (List.mem_range.mp hi)) h.1

theorem periods_are_frame (n : Nat) (d : Assignment) :
    (periods (family n)).Holds d ↔ (frame n).Holds d := by
  have homogeneous : AffineTriangularPivots.Homogeneous (frame n) := by
    intro e he
    rcases List.mem_cons.mp he with atHead | hs
    · rw [atHead]
      rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      rfl
  have kernel_same : (kernel (frame n)).Holds d ↔ (frame n).Holds d := by
    simp only [kernel,AffineSystem.Holds,List.forall_mem_map]
    exact forall₂_congr fun e he => by
      unfold AffineEquation.Holds
      rw [homogeneous e he]
  change AffineSystem.Holds (kernel (frame n) ++ BinaryTorsoPath.TwoCut.ScopedFlips.compile (pad (body n))) d ↔ _
  rw [append_holds,kernel_same]
  exact ⟨And.left,fun model => ⟨model,permits_frame model⟩⟩

private theorem board_visible (n : Nat) {e : AffineRows.Eqn} (he : e ∈ frame n) {v : Nat} (hv : v ∈ e.vars) :
    v ∈ labels (family n) :=
  List.mem_dedup.mpr (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))

private theorem pair_visible (n : Nat) {i : Nat} (hi : i < n) :
    left i ∈ labels (family n) ∧ right i ∈ labels (family n) := by
  have member : pairRow i ∈ frame n := List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hi))
  exact ⟨board_visible n member (by simp [pairRow]),board_visible n member (by simp [pairRow])⟩

private def indexedMask {n : Nat} (bits : Fin n → Bool) (v : Nat) : Bool :=
  if v = 0 then false else if h : (v-1)/2 < n then bits ⟨(v-1)/2,h⟩ else false

private theorem mask_left {n i : Nat} (bits : Fin n → Bool) (hi : i < n) :
    indexedMask bits (left i) = bits ⟨i,hi⟩ := by
  have nonzero : left i ≠ 0 := by unfold left; omega
  have index : (left i-1)/2 = i := by unfold left; omega
  simp [indexedMask,nonzero,index,hi]

private theorem mask_right {n i : Nat} (bits : Fin n → Bool) (hi : i < n) :
    indexedMask bits (right i) = bits ⟨i,hi⟩ := by
  have nonzero : right i ≠ 0 := by unfold right; omega
  have index : (right i-1)/2 = i := by unfold right; omega
  simp [indexedMask,nonzero,index,hi]

theorem many_periods (n : Nat) :
    2^n ≤ Nat.card (AffineTriangularPivots.Visible (periods (family n)) (labels (family n))) := by
  let P := AffineTriangularPivots.Visible (periods (family n)) (labels (family n))
  have valid (bits : Fin n → Bool) : (periods (family n)).Holds (indexedMask bits) := by
    apply (periods_are_frame n _).mpr
    exact (frame_exact n _).mpr ⟨rfl,fun i hi => (mask_left bits hi).trans (mask_right bits hi).symm⟩
  let embed : (Fin n → Bool) → P := fun bits => ⟨fun v => indexedMask bits v.val,⟨_,valid bits,fun _ => rfl⟩⟩
  have injective : Function.Injective embed := by
    intro x y same
    funext i
    let v : ↑(labels (family n)).toFinset := ⟨left i,List.mem_toFinset.mpr (pair_visible n i.isLt).1⟩
    have read := congrArg (fun (p : P) => p.val v) same
    change indexedMask x (left i) = indexedMask y (left i) at read
    simpa only [mask_left x i.isLt,mask_left y i.isLt,Fin.eta] using read
  let _ : Finite P := Finite.of_injective _
    (AffineTriangularPivots.observe_bijective (periods_zero (family n)) (labels (family n))).1
  have inputCount : Nat.card (Fin n → Bool) = 2^n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact inputCount ▸ Nat.card_le_card_of_injective embed injective

theorem refutes_all {n : Nat} (nonempty : 0 < n) : refutes 0 (family n) = true := by
  change emptyOrCovered (representative (family n)) = true
  apply (emptyOrCovered_exact _).mpr
  have used : row (port 0) low ∈ body n := (bucket_match nonempty low).mpr (.inl rfl)
  refine .inr ⟨_,used,fun a ha => ?_⟩
  obtain ⟨pins,model⟩ := (append_holds _ _ a).mp ha
  have period := (periods_are_frame n a).mpr model
  have shape : BinaryTorsoPath.TwoCut.ScopedFlips.width (pad (family n).2) = true :=
    (BinaryTorsoPath.TwoCut.ScopedFlips.width_exact _).mpr (body_width n)
  have onPivots : AffineTriangularPivots.sameAt
      (AffineTriangularPivots.pivots (periods (family n)) (labels (family n))) a (fun _ => false) := by
    simpa only [selected,shape,ite_true] using (cold_exact _ _).mp pins
  have all := models_equal_on_names (periods_zero (family n)) (labels (family n)) period
    (zero_model (periods_zero (family n))) onPivots
  have listed := pair_visible n nonempty
  have guard : a 0 = false := ((frame_exact n a).mp model).1
  apply (row_fails (port 0) low a).mpr
  change (a (left 0),a (right 0),a 0) = (false,false,false)
  rw [all _ listed.1,all _ listed.2,guard]

def uniformBit (bit : Bool) (v : Nat) : Bool := if v=0 then false else bit

theorem prior_declines (n : Nat) : emptyOrCovered (family n) = false := by
  have onBoard (bit : Bool) : (frame n).Holds (uniformBit bit) := by
    apply (frame_exact n _).mpr
    refine ⟨rfl,fun i _ => ?_⟩
    have a : left i ≠ 0 := by unfold left; omega
    have b : right i ≠ 0 := by unfold right; omega
    simp [uniformBit,a,b]
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (emptyOrCovered_exact _).mp yes with dead | ⟨c,hc,cover⟩
  · exact dead ⟨uniformBit false,onBoard false⟩
  · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hc
    have a : left i ≠ 0 := by unfold left; omega
    have b : right i ≠ 0 := by unfold right; omega
    simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · have no := cover (uniformBit true) (onBoard true)
      have eq := (row_fails (port i) low _).mp no
      change (uniformBit true (left i),uniformBit true (right i),uniformBit true 0) = low at eq
      simp [low,uniformBit,a,b] at eq
    · have no := cover (uniformBit false) (onBoard false)
      have eq := (row_fails (port i) high _).mp no
      change (uniformBit false (left i),uniformBit false (right i),uniformBit false 0) = high at eq
      simp [high,uniformBit] at eq

def changed : Query := (frame 1,[row (port 0) low,row (port 0) (true,false,false)])

theorem same_support : changed.2.map (List.map Prod.fst) = (family 1).2.map (List.map Prod.fst) := rfl

theorem changed_model : Satisfiable changed := by
  refine ⟨uniformBit true,?_ ,by decide +kernel⟩
  apply (frame_exact 1 _).mpr
  refine ⟨rfl,fun i _ => ?_⟩
  have a : left i ≠ 0 := by unfold left; omega
  have b : right i ≠ 0 := by unfold right; omega
  simp [uniformBit,a,b]

theorem changed_declines (k : Nat) : refutes k changed = false :=
  Bool.eq_false_iff.mpr fun yes => (refutes_sound yes) changed_model

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.Controls

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.Controls.periods_are_frame
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.Controls.many_periods
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.Controls.refutes_all
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.Controls.changed_declines
