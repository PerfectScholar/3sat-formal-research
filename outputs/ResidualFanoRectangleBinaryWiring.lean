import ResidualFanoRectangleNative
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open Projection (packet)

set_option maxHeartbeats 2450000
set_option maxRecDepth 8000

def sharedName (x : Nat) : Nat := 2*x
def slot (i : Nat) (j : Fin 7) : Nat := 14*i+2*j.val+1

def layout (i : Nat) : Site :=
  ((slot i 0,slot i 1,slot i 2),slot i 3,slot i 4,slot i 5,slot i 6)

def names (s : Site) : List Nat := Projection.inside s ++ Projection.ports s

def wire (v : Nat) (l : Literal Nat) : CNF Nat :=
  CommonQuotient.rows v (sharedName l.1) (!l.2)

def literalAt (r : Clause Nat) (k : Nat) : Literal Nat := r.getD k (0,false)

def wiresAt (third : Fin 7) (q : Clause Nat × Nat) : CNF Nat :=
  wire (slot q.2 0) (literalAt q.1 0) ++ wire (slot q.2 1) (literalAt q.1 1) ++
    wire (slot q.2 third) (literalAt q.1 2)

def wires (q : Clause Nat × Nat) : CNF Nat := wiresAt 4 q
def exteriorAt (third : Fin 7) (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap (wiresAt third)
def exterior (f : CNF Nat) : CNF Nat := exteriorAt 4 f
def packets (f : CNF Nat) : List Site := (List.range f.length).map layout
def encodeAt (third : Fin 7) (f : CNF Nat) : CNF Nat := exteriorAt third f ++ Overlap.packetBank (packets f)
def encode (f : CNF Nat) : CNF Nat := encodeAt 4 f

def rejectionSource : CNF Nat :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [(0,a),(1,b),(2,c)]

def image (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then encode f else encode rejectionSource

def Wired (f : CNF Nat) : Prop :=
  ∃ base : CNF Nat, ∃ ss : List Site,
    LocalBinary.Binary base ∧ base.Satisfiable ∧ (Overlap.packetBank ss).Satisfiable ∧
      (∀ s ∈ ss,(names s).Nodup ∧ ((names s).filter base.vars.contains).length ≤ 3) ∧
      ss.Pairwise (fun s t => List.Disjoint (names s) (names t)) ∧ f = base ++ Overlap.packetBank ss

theorem slot_injective : Function.Injective (fun p : Nat × Fin 7 => slot p.1 p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change 14*i+2*x.val+1 = 14*j+2*y.val+1 at h
  have boundX := x.isLt
  have boundY := y.isLt
  have ij : i = j := by omega
  have xy : x = y := Fin.ext (by omega)
  exact Prod.ext ij xy

theorem names_layout (i : Nat) : names (layout i) = (List.finRange 7).map (slot i) := rfl

theorem packets_disjoint (f : CNF Nat) :
    (∀ s ∈ packets f,(names s).Nodup) ∧
      (packets f).Pairwise (fun s t => List.Disjoint (names s) (names t)) := by
  constructor
  · intro s used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    rw [names_layout]
    exact (List.nodup_finRange 7).map (fun a b h => congrArg Prod.snd (@slot_injective (i,a) (i,b) h))
  · apply List.pairwise_map.mpr
    change (List.range f.length).Pairwise (fun i j => List.Disjoint (names (layout i)) (names (layout j)))
    apply (List.nodup_range).imp
    intro i j different x here there
    rw [names_layout] at here there
    obtain ⟨a,_,ha⟩ := List.mem_map.mp here
    obtain ⟨b,_,hb⟩ := List.mem_map.mp there
    exact different (congrArg Prod.fst (@slot_injective (i,a) (j,b) (ha.trans hb.symm)))

theorem exteriorAt_width (third : Fin 7) (f : CNF Nat) :
    ∀ r ∈ exteriorAt third f,r.length = 2 := by
  intro r orig
  obtain ⟨q,_,used⟩ := List.mem_flatMap.mp orig
  have w (x : Nat) (l : Literal Nat) : ∀ c ∈ wire x l,c.length = 2 := by
    intro c found
    simp only [wire,CommonQuotient.rows,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl <;> rfl
  simp only [wiresAt,List.mem_append] at used
  rcases used with (u | v) | z
  · exact w _ _ _ u
  · exact w _ _ _ v
  · exact w _ _ _ z

theorem exterior_binary (f : CNF Nat) : LocalBinary.Binary (exterior f) :=
  fun r h => (exteriorAt_width 4 f r h).le

private theorem wire_names {v x : Nat} {l : Literal Nat} {r : Clause Nat} {b : Bool}
    (hr : r ∈ wire v l) (seen : (x,b) ∈ r) : x = v ∨ x = sharedName l.1 := by
  simp only [wire,CommonQuotient.rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at seen <;> tauto

theorem exteriorAt_slots {f : CNF Nat} {i : Nat} {j third : Fin 7}
    (touches : slot i j ∈ (exteriorAt third f).vars) : j = 0 ∨ j = 1 ∨ j = third := by
  obtain ⟨r,used,b,literal⟩ := CNF.mem_vars.mp touches
  obtain ⟨q,_,between⟩ := List.mem_flatMap.mp used
  have fromWire {k : Fin 7} {l : Literal Nat} (selected : r ∈ wire (slot q.2 k) l)
      (terminal : k = 0 ∨ k = 1 ∨ k = third) : j = 0 ∨ j = 1 ∨ j = third := by
    rcases wire_names selected literal with localName | externalName
    · have same : j = k := congrArg Prod.snd (@slot_injective (i,j) (q.2,k) localName)
      rwa [same]
    · unfold slot sharedName at externalName
      omega
  simp only [wiresAt,List.mem_append] at between
  rcases between with (a | b) | c
  · exact fromWire a (Or.inl rfl)
  · exact fromWire b (Or.inr (Or.inl rfl))
  · exact fromWire c (Or.inr (Or.inr rfl))

theorem exterior_slots {f : CNF Nat} {i : Nat} {j : Fin 7}
    (touches : slot i j ∈ (exterior f).vars) : j = 0 ∨ j = 1 ∨ j = 4 :=
  exteriorAt_slots (third := 4) touches

theorem exteriorAt_includes_slots (third : Fin 7) {f : CNF Nat} {i : Nat} (hi : i < f.length)
    {j : Fin 7} (needed : j = 0 ∨ j = 1 ∨ j = third) : slot i j ∈ (exteriorAt third f).vars := by
  let r := f[i]
  have numbered : (r,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [r,hi])
  have leads (v : Nat) (l : Literal Nat) (included : wire v l ⊆ wiresAt third (r,i)) :
      v ∈ (exteriorAt third f).vars := by
    let c : Clause Nat := [(v,false),(sharedName l.1,!(!l.2))]
    have one : c ∈ wire v l := List.mem_cons_self
    exact CNF.mem_vars.mpr ⟨c,List.mem_flatMap.mpr ⟨(r,i),numbered,included one⟩,false,List.mem_cons_self⟩
  rcases needed with rfl | rfl | rfl
  · exact leads _ _ (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
  · exact leads _ _ (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
  · exact leads _ _ (fun _ h => List.mem_append_right _ h)

theorem exteriorAt_touches_at_most_three (third : Fin 7) (f : CNF Nat) {s : Site} (used : s ∈ packets f) :
    ((names s).filter (exteriorAt third f).vars.contains).length ≤ 3 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  have unique := ((packets_disjoint f).1 _ used).filter (exteriorAt third f).vars.contains
  have contained : (names (layout i)).filter (exteriorAt third f).vars.contains ⊆ [slot i 0,slot i 1,slot i third] := by
    intro x hx
    obtain ⟨packetName,live⟩ := List.mem_filter.mp hx
    rw [names_layout] at packetName
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp packetName
    rcases exteriorAt_slots (List.contains_iff_mem.mp live) with rfl | rfl | rfl <;> simp
  exact List.Nodup.length_le_of_subset unique contained

theorem exterior_touches_at_most_three (f : CNF Nat) {s : Site} (used : s ∈ packets f) :
    ((names s).filter (exterior f).vars.contains).length ≤ 3 := exteriorAt_touches_at_most_three 4 f used

private theorem wire_exact (a : Nat → Bool) (x : Nat) (l : Literal Nat) :
    (wire x l).eval a = true ↔ a x = l.eval (fun n => a (sharedName n)) := by
  rw [wire,CommonQuotient.rows_eval]
  obtain ⟨n,pol⟩ := l
  cases pol <;> cases h : a (sharedName n) <;>
    simp [SignedPropagationSubstitution.signedValue,Literal.eval,h]

theorem wiresAt_exact (third : Fin 7) (a : Nat → Bool) (r : Clause Nat) (i : Nat) :
    (wiresAt third (r,i)).eval a = true ↔
      a (slot i 0) = (literalAt r 0).eval (fun n => a (sharedName n)) ∧
      a (slot i 1) = (literalAt r 1).eval (fun n => a (sharedName n)) ∧
      a (slot i third) = (literalAt r 2).eval (fun n => a (sharedName n)) := by
  simp only [wiresAt,CNF.eval_append,Bool.and_eq_true,wire_exact,and_assoc]

private theorem wires_exact (a : Nat → Bool) (r : Clause Nat) (i : Nat) :
    (wires (r,i)).eval a = true ↔
      a (slot i 0) = (literalAt r 0).eval (fun n => a (sharedName n)) ∧
      a (slot i 1) = (literalAt r 1).eval (fun n => a (sharedName n)) ∧
      a (slot i 4) = (literalAt r 2).eval (fun n => a (sharedName n)) := wiresAt_exact 4 a r i

private theorem clause_nae (r : Clause Nat) (width : r.length = 3) (a : Nat → Bool) :
    (r.eval a = true ∧ r.eval (fun v => !(a v)) = true) ↔
      (literalAt r 0).eval a ≠ (literalAt r 2).eval a ∨ (literalAt r 1).eval a ≠ (literalAt r 2).eval a := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  simp only [literalAt,List.getD_cons_zero,List.getD_cons_succ,
    Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_complement]
  cases x.eval a <;> cases y.eval a <;> cases z.eval a <;> decide

theorem packet_necessary {a : Nat → Bool} {i : Nat} (model : (packet (layout i)).eval a = true) :
    a (slot i 0) ≠ a (slot i 4) ∨ a (slot i 1) ≠ a (slot i 4) :=
  ((packet_pairs _ a).mp model).2 (slot i 4,slot i 0,slot i 1) (by simp [Projection.triangles,layout])

theorem packet_sufficient {a : Nat → Bool} {i : Nat}
    (unusedTwo : a (slot i 2) = !(a (slot i 4))) (unusedThree : a (slot i 3) = !(a (slot i 4)))
    (sameV : a (slot i 4) = a (slot i 5)) (sameW : a (slot i 4) = a (slot i 6))
    (mixed : a (slot i 0) ≠ a (slot i 4) ∨ a (slot i 1) ≠ a (slot i 4)) :
    (packet (layout i)).eval a = true := by
  apply (packet_pairs _ a).mpr
  refine ⟨(Projection.equations_exact _ a).mpr ⟨sameV,sameW⟩,?_⟩
  intro t ht
  simp only [Projection.triangles,layout,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mixed
  · exact Or.inl (by simp [unusedTwo,layout])
  · exact Or.inr (by simp [unusedTwo,layout])
  · exact Or.inr (by simp [unusedThree,layout])
  · exact Or.inr (by simp [unusedThree,layout])
  · exact Or.inr (by simp [unusedTwo,layout])

private def localValue (f : CNF Nat) (a : Nat → Bool) (p : Nat × Fin 7) : Bool :=
  let r := f[p.1]?.getD []
  if p.2 = 0 then (literalAt r 0).eval a else
    if p.2 = 1 then (literalAt r 1).eval a else
      if p.2 = 2 ∨ p.2 = 3 then !((literalAt r 2).eval a) else (literalAt r 2).eval a

private noncomputable def extend (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v / 2) else
    localValue f a (Function.invFun (fun p : Nat × Fin 7 => slot p.1 p.2) v)

private theorem extend_shared (f : CNF Nat) (a : Nat → Bool) (v : Nat) :
    extend f a (sharedName v) = a v := by
  have h : (2*v)%2 = 0 := by omega
  have d : (2*v)/2 = v := by omega
  simp only [extend,sharedName,h,ite_true,d]

private theorem extend_slot (f : CNF Nat) (a : Nat → Bool) (i : Nat) (j : Fin 7) :
    extend f a (slot i j) = localValue f a (i,j) := by
  have odd : (slot i j)%2 ≠ 0 := by unfold slot; omega
  rw [extend,ite_eq_right odd]
  exact congrArg (localValue f a) (Function.leftInverse_invFun slot_injective (i,j))

theorem exteriorAt_extends {third : Fin 7} (terminal : third = 4 ∨ third = 5 ∨ third = 6)
    (f : CNF Nat) (a : Nat → Bool) :
    ∃ b : Nat → Bool,(∀ v,b (sharedName v) = a v) ∧ (exteriorAt third f).eval b = true := by
  let b := extend f a
  have read : (fun n => b (sharedName n)) = a := funext (extend_shared f a)
  refine ⟨b,extend_shared f a,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
  rintro ⟨r,i⟩ used
  have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp used
  rw [wiresAt_exact,read]
  rcases terminal with rfl | rfl | rfl <;> simp [b,extend_slot,localValue,atIndex]

theorem exterior_extends (f : CNF Nat) (a : Nat → Bool) :
    ∃ b : Nat → Bool,(∀ v,b (sharedName v) = a v) ∧ (exterior f).eval b = true :=
  exteriorAt_extends (Or.inl rfl) f a

theorem packet_bank_satisfiable (f : CNF Nat) : (Overlap.packetBank (packets f)).Satisfiable := by
  let a (v : Nat) : Bool := decide (9 ≤ v % 14)
  have remainder (i : Nat) (j : Fin 7) : (slot i j) % 14 = 2*j.val+1 := by
    unfold slot
    have bounded := j.isLt
    omega
  refine ⟨a,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
  intro s used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  apply packet_sufficient <;> simp [a,remainder]

theorem encodeAt_wired {third : Fin 7} (terminal : third = 4 ∨ third = 5 ∨ third = 6)
    (f : CNF Nat) : Wired (encodeAt third f) := by
  obtain ⟨b,_,model⟩ := exteriorAt_extends terminal f (fun _ => false)
  refine ⟨exteriorAt third f,packets f,fun r h => (exteriorAt_width third f r h).le,
    ⟨b,model⟩,packet_bank_satisfiable f,
    ?_,(packets_disjoint f).2,rfl⟩
  exact fun s hs => ⟨(packets_disjoint f).1 s hs,exteriorAt_touches_at_most_three third f hs⟩

theorem encode_wired (f : CNF Nat) : Wired (encode f) := encodeAt_wired (Or.inl rfl) f

theorem encodeAt_eval {third : Fin 7} (terminal : third = 4 ∨ third = 5 ∨ third = 6)
    (f : CNF Nat) (a : Nat → Bool) : (encodeAt third f).eval a = true ↔ (encode f).eval a = true := by
  have same (packetsTrue : (Overlap.packetBank (packets f)).eval a = true) :
      (exteriorAt third f).eval a = true ↔ (exterior f).eval a = true := by
    simp only [exterior,exteriorAt,CNF.eval_flatMap_eq_true_iff]
    apply forall₂_congr
    rintro ⟨r,i⟩ used
    have hi := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp used)).choose
    have placed : layout i ∈ packets f := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have packetTrue := (CNF.eval_flatMap_eq_true_iff ..).mp packetsTrue (layout i) placed
    have ⟨sameV,sameW⟩ := (Projection.equations_exact _ a).mp ((packet_pairs _ a).mp packetTrue).1
    have equal : a (slot i 4) = a (slot i third) := by
      rcases terminal with rfl | rfl | rfl
      · rfl
      · exact sameV
      · exact sameW
    rw [wiresAt_exact,wiresAt_exact,← equal]
  simp only [encode,encodeAt,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨left,right⟩ => ⟨(same right).mp left,right⟩,fun ⟨left,right⟩ => ⟨(same right).mpr left,right⟩⟩

theorem image_wired (f : CNF Nat) : Wired (image f) := by
  unfold image
  split
  · exact encode_wired f
  · exact encode_wired rejectionSource

theorem encode_project {f : CNF Nat} (proper : f.IsExactThreeDistinct) (external : Nat → Bool) :
    (∃ a : Nat → Bool,(∀ v,a (sharedName v) = external v) ∧ (encode f).eval a = true) ↔
      f.evalNAE external = true := by
  constructor
  · rintro ⟨a,agrees,model⟩
    let values (v : Nat) := a (sharedName v)
    have both := Bool.and_eq_true_iff.mp (show ((exterior f).eval a && (Overlap.packetBank (packets f)).eval a) = true by
      simpa only [encode,encodeAt,exterior,CNF.eval_append] using model)
    have checked (r : Clause Nat) (used : r ∈ f) :
        r.eval values = true ∧ r.eval (fun v => !(values v)) = true := by
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp used
      have atIndex := List.mk_mem_zipIdx_iff_getElem?.mpr hi
      have placed : layout i ∈ packets f :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).choose,rfl⟩
      have onWires := (wires_exact a r i).mp ((CNF.eval_flatMap_eq_true_iff ..).mp both.1 (r,i) atIndex)
      have onPacket := (CNF.eval_flatMap_eq_true_iff ..).mp both.2 (layout i) placed
      apply (clause_nae r (proper r used).1 values).mpr
      simpa only [values,← onWires.1,← onWires.2.1,← onWires.2.2] using packet_necessary onPacket
    rw [← (show values = external from funext agrees)]
    exact Bool.and_eq_true_iff.mpr
      ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => (checked r hr).1),
        (CNF.eval_eq_true_iff ..).mpr (fun r hr => (checked r hr).2)⟩
  · intro model
    let a := external
    let b := extend f a
    have obs := Bool.and_eq_true_iff.mp model
    have row (r : Clause Nat) (hr : r ∈ f) :
        (literalAt r 0).eval a ≠ (literalAt r 2).eval a ∨ (literalAt r 1).eval a ≠ (literalAt r 2).eval a :=
      (clause_nae r (proper r hr).1 a).mp
        ⟨(CNF.eval_eq_true_iff ..).mp obs.1 r hr,(CNF.eval_eq_true_iff ..).mp obs.2 r hr⟩
    have eqValues : (fun n => b (sharedName n)) = a := funext (extend_shared f a)
    refine ⟨b,extend_shared f a,?_⟩
    rw [encode,encodeAt,CNF.eval_append,Bool.and_eq_true]
    constructor
    · apply (CNF.eval_flatMap_eq_true_iff ..).mpr
      rintro ⟨r,i⟩ used
      have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp used
      rw [wiresAt_exact,eqValues]
      simp [b,extend_slot,localValue,atIndex]
    · apply (CNF.eval_flatMap_eq_true_iff ..).mpr
      intro s used
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      have inRange : i < f.length := List.mem_range.mp hi
      let r := f[i]
      have entry : f[i]? = some r := by simp [r,inRange]
      have rMem : r ∈ f := List.mem_iff_getElem?.mpr ⟨i,entry⟩
      apply packet_sufficient
      · simp [b,extend_slot,localValue,entry]
      · simp [b,extend_slot,localValue,entry]
      · simp [b,extend_slot,localValue,entry]
      · simp [b,extend_slot,localValue,entry]
      · simpa [b,extend_slot,localValue,entry] using row r rMem

theorem encode_exact {f : CNF Nat} (proper : f.IsExactThreeDistinct) :
    (encode f).Satisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨w,model⟩
    exact ⟨_,(encode_project proper (fun v => w (sharedName v))).mp ⟨w,fun _ => rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨w,_,sat⟩ := (encode_project proper a).mpr model
    exact ⟨w,sat⟩

private theorem rejection_not_NAE : ¬ rejectionSource.NAESatisfiable := by
  rintro ⟨a,model⟩
  have used : ∀ x y z : Bool,[(0,x),(1,y),(2,z)] ∈ rejectionSource := by
    intro x y z
    cases x <;> cases y <;> cases z <;> decide +kernel
  have positive : rejectionSource.eval a = true := (Bool.and_eq_true_iff.mp model).1
  have impossible := (CNF.eval_eq_true_iff ..).mp positive _ (used (!(a 0)) (!(a 1)) (!(a 2)))
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2] at impossible

theorem rejection_encoded_false : ¬ (encode rejectionSource).Satisfiable :=
  fun h => rejection_not_NAE ((encode_exact ((EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel))).mp h)

theorem image_exact (f : CNF Nat) : (image f).Satisfiable ↔ f ∈ NAEEUThreeSAT := by
  by_cases shape : EUThreeSAT.syntaxCheck f = true
  · have proper := (EUThreeSAT.syntaxCheck_iff f).mp shape
    rw [image,ite_eq_left shape,encode_exact proper]
    exact ⟨fun h => ⟨proper,h⟩,fun h => h.2⟩
  · have no : ¬ f.IsExactThreeDistinct := fun h => shape ((EUThreeSAT.syntaxCheck_iff f).mpr h)
    rw [image,ite_eq_right shape]
    exact ⟨fun h => (rejection_encoded_false h).elim,fun h => (no h.1).elim⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring
