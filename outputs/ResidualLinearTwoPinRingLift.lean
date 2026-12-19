import ResidualLinearTwoPinRing
import SupportBlindNative

/-! Put the literals of each source variable on an even implication ring.
Two positive guards alternate around all rings. Setting both guards to false
recovers the binary rings and the clauses linking their variable classes. -/
namespace CanonicalResidual.LinearTwoPinMinimum.RingLift

open Cslib.Logic.PL Finset DistinctSupports

def name (v i : Nat) : Nat := Nat.pair v i + 2

def owner (x : Nat) : Nat := (Nat.unpair (x-2)).1

def period (f : CNF Nat) : Nat := 2*(f.length+2)

def edge (n v i : Nat) : Clause Nat := [(name v i,false),(name v (Ring.successor n i),true)]

def guardedEdge (n v i : Nat) : Clause Nat := (i % 2,true) :: edge n v i

def track (n v : Nat) : CNF Nat := (List.range n).map (edge n v)

def binaryPart (f : CNF Nat) : CNF Nat :=
  f.distinctVars.flatMap (track (period f))

def guards (f : CNF Nat) : CNF Nat :=
  f.distinctVars.flatMap (fun v => (List.range (period f)).map (guardedEdge (period f) v))

def payloadRow (r : Clause Nat) (i : Nat) : Clause Nat := r.relabel (fun v => name v (2*i))

def payload (f : CNF Nat) : CNF Nat := f.zipIdx.map (fun p => payloadRow p.1 p.2)

def lift (f : CNF Nat) : CNF Nat := guards f ++ payload f

def cofactor (f : CNF Nat) : CNF Nat := binaryPart f ++ payload f

def pins : Clause Nat := twoPins 0 1 false false

theorem name_eq {u v i j : Nat} : name u i = name v j ↔ u = v ∧ i = j := by
  simp [name,Nat.pair_eq_pair]

theorem name_large (v i : Nat) : 2 ≤ name v i := by simp [name]

theorem owner_name (v i : Nat) : owner (name v i) = v := by simp [owner,name,Nat.unpair_pair]

theorem track_relabel (n v : Nat) : track n v = (Ring.ring n).relabel (fun i => name v (i-2)) := by
  simp [track,Ring.ring,CNF.relabel,List.map_map,Function.comp_def,edge,Ring.edge,Clause.relabel]

theorem track_uniform {n v i : Nat} {a : Nat → Bool} (model : (track n v).eval a = true) (used : i < n) :
    a (name v i) = a (name v 0) := by
  rw [track_relabel,CNF.eval_relabel] at model
  simpa [Function.comp_def] using Ring.ring_uniform model used

theorem track_constant (n v : Nat) (a : Nat → Bool) : (track n v).eval (a ∘ owner) = true := by
  rw [track_relabel,CNF.eval_relabel]
  simpa [Function.comp_def,owner_name] using Ring.ring_constant n (a v)

theorem track_subset {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) : track (period f) v ⊆ binaryPart f :=
  fun _ hr => List.mem_flatMap.mpr ⟨v,CNF.mem_distinctVars.mpr used,hr⟩

theorem binary_models (f : CNF Nat) (a : Nat → Bool) : (binaryPart f).eval (a ∘ owner) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨v,_,here⟩ := List.mem_flatMap.mp used
  exact (CNF.eval_eq_true_iff ..).mp (track_constant (period f) v a) r here

theorem payload_source {f : CNF Nat} {r : Clause Nat} (used : r ∈ payload f) :
    ∃ c i, f[i]? = some c ∧ r = payloadRow c i := by
  obtain ⟨⟨c,i⟩,listed,rfl⟩ := List.mem_map.mp used
  exact ⟨c,i,List.mk_mem_zipIdx_iff_getElem?.mp listed,rfl⟩

theorem source_payload {f : CNF Nat} {c : Clause Nat} {i : Nat} (used : f[i]? = some c) : payloadRow c i ∈ payload f :=
  List.mem_map.mpr ⟨(c,i),List.mk_mem_zipIdx_iff_getElem?.mpr used,rfl⟩

theorem payload_models (f : CNF Nat) (a : Nat → Bool) : (payload f).eval (a ∘ owner) = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  have localModel (r : Clause Nat) (i : Nat) : (payloadRow r i).eval (a ∘ owner) = r.eval a := by
    rw [payloadRow,Clause.eval_relabel]
    congr 1
    funext v
    simp only [Function.comp_apply,owner_name]
  constructor
  · intro all c used
    obtain ⟨i,listed⟩ := List.mem_iff_getElem?.mp used
    rw [← localModel c i]
    exact all _ (source_payload listed)
  · intro all r used
    obtain ⟨c,i,listed,rfl⟩ := payload_source used
    rw [localModel]
    exact all c (List.mem_iff_getElem?.mpr ⟨i,listed⟩)

theorem cofactor_eval {f : CNF Nat} {a : Nat → Bool} (core : (binaryPart f).eval a = true) :
    (cofactor f).eval a = f.eval (fun v => a (name v 0)) := by
  rw [cofactor,CNF.eval_append,core,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  have localModel {r : Clause Nat} {i : Nat} (located : f[i]? = some r) :
      (payloadRow r i).eval a = r.eval (fun v => a (name v 0)) := by
    rw [payloadRow,Clause.eval_relabel]
    apply Clause.eval_congr
    rintro ⟨v,b⟩ lit
    have active : v ∈ f.vars := CNF.mem_vars.mpr ⟨r,List.mem_iff_getElem?.mpr ⟨i,located⟩,b,lit⟩
    have trackModel : (track (period f) v).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp core c (track_subset active hc)
    have index := (List.getElem?_eq_some_iff.mp located).1
    exact track_uniform trackModel (by unfold period; omega)
  constructor
  · intro all c used
    obtain ⟨i,located⟩ := List.mem_iff_getElem?.mp used
    rw [← localModel located]
    exact all _ (source_payload located)
  · intro all r used
    obtain ⟨c,i,located,rfl⟩ := payload_source used
    rw [localModel located]
    exact all c (List.mem_iff_getElem?.mpr ⟨i,located⟩)

theorem cofactor_sat (f : CNF Nat) : (cofactor f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    have core : (binaryPart f).eval a = true := (Bool.and_eq_true_iff.mp (by simpa only [cofactor,CNF.eval_append] using model)).1
    exact ⟨fun v => a (name v 0),(cofactor_eval core).symm ▸ model⟩
  · rintro ⟨a,model⟩
    exact ⟨a ∘ owner,by simp only [cofactor,CNF.eval_append,binary_models,payload_models,model,Bool.and_self]⟩

theorem payload_support (c : Clause Nat) (i : Nat) :
    support (payloadRow c i) = (support c).image (fun v => name v (2*i)) := by
  ext x
  simp [support,payloadRow,Clause.relabel,List.map_map,Function.comp_def]

private theorem payload_no_pin {f : CNF Nat} {pin : Nat} (small : pin < 2) : pin ∉ (payload f).vars := by
  intro used
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨c,i,_,rfl⟩ := payload_source hr
  have found : pin ∈ support (payloadRow c i) := support_mem.mpr ⟨(pin,b),lit,rfl⟩
  rw [payload_support] at found
  obtain ⟨v,_,eq⟩ := Finset.mem_image.mp found
  exact (Nat.not_le_of_lt small) (eq ▸ name_large v (2*i))

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f ++ g : CNF Nat).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem pins_append (f g : CNF Nat) :
    (f ++ g : CNF Nat).restrictList pins = f.restrictList pins ++ g.restrictList pins := by
  simp only [pins,twoPins,CNF.restrictList_cons,CNF.restrictList_nil,restrict_append]

private theorem pins_flatMap {A : Type} (xs : List A) (rows : A → CNF Nat) :
    CNF.restrictList (xs.flatMap rows) pins = xs.flatMap (fun x => (rows x).restrictList pins) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,pins_append,ih]

private theorem pins_guarded (n v i : Nat) :
    CNF.restrictList [guardedEdge n v i] pins = [edge n v i] := by
  have noPin (j : Nat) : name v j ≠ 0 ∧ name v j ≠ 1 := by have := name_large v j; omega
  have mod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases mod with pin | pin <;>
    simp [pins,twoPins,guardedEdge,edge,CNF.restrict,List.mem_cons,pin,
      (noPin i).1,(noPin i).2,Ne.symm (noPin i).1,Ne.symm (noPin i).2,
      (noPin (Ring.successor n i)).1,(noPin (Ring.successor n i)).2,
      Ne.symm (noPin (Ring.successor n i)).1,Ne.symm (noPin (Ring.successor n i)).2]

private theorem pins_ring (n v : Nat) (indices : List Nat) :
    CNF.restrictList (indices.map (guardedEdge n v)) pins = indices.map (edge n v) := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    change CNF.restrictList ([guardedEdge n v i] ++ tail.map (guardedEdge n v)) pins = _
    rw [pins_append,pins_guarded,ih]
    rfl

theorem lift_pins (f : CNF Nat) : (lift f).restrictList pins = cofactor f := by
  rw [lift,cofactor,pins_append]
  have pay : (payload f).restrictList pins = payload f := by
    simp only [pins,twoPins,CNF.restrictList_cons,CNF.restrictList_nil,
      CNF.restrict_eq_self_of_notMem_vars (payload_no_pin (by decide : 0 < 2)),
      CNF.restrict_eq_self_of_notMem_vars (payload_no_pin (by decide : 1 < 2))]
  rw [pay,guards,pins_flatMap]
  simp only [pins_ring]
  rfl

theorem lift_sat (f : CNF Nat) (shape : ∀ r ∈ f, r ≠ []) : (lift f).Satisfiable := by
  let a (x : Nat) : Bool := if x < 2 then true else
    ((f[(Nat.unpair (x-2)).2/2]?.bind List.head?).map Prod.snd).getD false
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  rcases List.mem_append.mp used with fromGuard | fromPayload
  · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp fromGuard
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
    have small : i % 2 < 2 := by omega
    have atPin : a (i % 2) = true := ite_eq_left small
    simp [guardedEdge,Clause.eval_cons,Literal.eval,atPin]
  · obtain ⟨c,i,here,rfl⟩ := payload_source fromPayload
    have nonempty := shape c (List.mem_iff_getElem?.mpr ⟨i,here⟩)
    obtain ⟨l,tail,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have even : 2*i/2 = i := by omega
    have read : a (name l.1 (2*i)) = l.2 := by
      have outside : ¬name l.1 (2*i) < 2 := Nat.not_lt_of_ge (name_large ..)
      simp only [a,ite_eq_right outside]
      simp [name,Nat.unpair_pair,even,here]
    simp [payloadRow,Clause.relabel,Clause.eval_cons,Literal.eval,read]


end CanonicalResidual.LinearTwoPinMinimum.RingLift
