import ResidualSignedChoiceHallCoverageAnchorPure

/-! A pair of propagation closures at a pivot can certify relations with every other name. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PropagationRepair (opposite)

set_option maxHeartbeats 1600000

abbrev Frame := CNF Nat × Clause Nat
abbrev Packet := Nat × Clause Nat × Clause Nat
abbrev Board := Frame × List Nat

def enables (known : Clause Nat) (l : Literal Nat) (r : Clause Nat) : Bool :=
  r.contains l && r.all (fun p => (p == l) || known.contains (opposite p))

def learns (p : Frame × Clause Nat) (l : Literal Nat) : Bool :=
  p.2.contains l || p.1.1.any (enables p.2 l)

def step (p : Frame × Clause Nat) : Clause Nat := p.1.2.filter (learns p)

def collect (p : Frame) : Clause Nat := (fun known => step (p,known))^[p.2.length] []

theorem step_sublist (p : Frame × Clause Nat) : (step p).Sublist p.1.2 := List.filter_sublist

private theorem enables_sound {a : Nat → Bool} {known : Clause Nat}
    (holds : ∀ l ∈ known,a l.1 = l.2) {r : Clause Nat}
    (accepted : r.eval a = true) {l : Literal Nat} (hit : enables known l r = true) : a l.1 = l.2 := by
  obtain ⟨p,used,sat⟩ := (Clause.eval_eq_true_iff ..).mp accepted
  have route := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hit).2 p used
  rw [Bool.or_eq_true] at route
  rcases route with same | blocked
  · rwa [← beq_iff_eq.mp same]
  · have conflict := holds _ (List.contains_iff_mem.mp blocked)
    change a p.1 = !p.2 at conflict
    rw [sat] at conflict
    cases bit : p.2 <;> simp [bit] at conflict

theorem step_sound {p : Frame × Clause Nat} {a : Nat → Bool} (model : p.1.1.eval a = true)
    (holds : ∀ l ∈ p.2,a l.1 = l.2) : ∀ l ∈ step p,a l.1 = l.2 := by
  intro l found
  have reason : (p.2.contains l || p.1.1.any (enables p.2 l)) = true := (List.mem_filter.mp found).2
  rw [Bool.or_eq_true] at reason
  rcases reason with prior | fresh
  · exact holds _ (List.contains_iff_mem.mp prior)
  · obtain ⟨r,hr,later⟩ := List.any_eq_true.mp fresh
    exact enables_sound holds ((CNF.eval_eq_true_iff ..).mp model r hr) later

theorem collect_sound {p : Frame} {a : Nat → Bool} (model : p.1.eval a = true) :
    ∀ l ∈ collect p,a l.1 = l.2 := by
  have sound (n : Nat) : ∀ l ∈ (fun known => step (p,known))^[n] [],a l.1 = l.2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_sound model ih
  exact sound p.2.length

def vocabulary (f : CNF Nat) : Clause Nat := f.flatten.dedup

def packet (p : Frame × Nat) : Packet :=
  let (f,letters) := p.1
  (p.2,collect (f.restrict p.2 false,letters),collect (f.restrict p.2 true,letters))

def board (f : CNF Nat) : Board := ((f,vocabulary f),f.distinctVars)

def packets (b : Board) : List Packet := b.2.map (fun v => packet (b.1,v))

theorem packets_count (f : CNF Nat) : (packets (board f)).length = f.distinctVars.length := by
  simp [packets,board]

def confirms (p : Packet) (v : Nat) (b : Bool) : Bool :=
  p.2.1.contains (v,b) && p.2.2.contains (v,!b)

def pairEdges (p : Packet × Nat) : List ParityReach.Edge :=
  if p.1.1 < p.2 then [(p.1.1,p.2,false),(p.1.1,p.2,true)].filter
    (fun e => confirms p.1 p.2 e.2.2) else []

def packetEdges (p : List Nat × Packet) : List ParityReach.Edge :=
  p.1.flatMap (fun v => pairEdges (p.2,v))

def combine (p : List Nat × List Packet) : List ParityReach.Edge :=
  p.2.flatMap (fun record => packetEdges (p.1,record))

def extract (f : CNF Nat) : List ParityReach.Edge :=
  let b := board f
  combine (b.2,packets b)

theorem extract_spec {f : CNF Nat} {u v : Nat} {b : Bool} :
    (u,v,b) ∈ extract f ↔ u ∈ f.distinctVars ∧ v ∈ f.distinctVars ∧ u < v ∧
      confirms (packet ((f,vocabulary f),u)) v b = true := by
  constructor
  · intro encoded
    obtain ⟨rec,found,inRec⟩ := List.mem_flatMap.mp encoded
    obtain ⟨root,rootLive,rfl⟩ := List.mem_map.mp found
    obtain ⟨target,targetLive,hit⟩ := List.mem_flatMap.mp inRec
    change (u,v,b) ∈ pairEdges (packet ((f,vocabulary f),root),target) at hit
    change (u,v,b) ∈
      (if root < target then [(root,target,false),(root,target,true)].filter
        (fun e : ParityReach.Edge => confirms (packet ((f,vocabulary f),root)) target e.2.2) else []) at hit
    by_cases distinct : root < target
    · rw [ite_eq_left distinct] at hit
      obtain ⟨key,proof⟩ := List.mem_filter.mp hit
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at key
      rcases key with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact ⟨rootLive,targetLive,distinct,proof⟩
      · exact ⟨rootLive,targetLive,distinct,proof⟩
    · rw [ite_eq_right distinct] at hit
      exact (List.not_mem_nil hit).elim
  · rintro ⟨rootLive,targetLive,order,hit⟩
    apply List.mem_flatMap.mpr
    refine ⟨packet ((f,vocabulary f),u),List.mem_map.mpr ⟨u,rootLive,rfl⟩,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨v,targetLive,?_⟩
    change (u,v,b) ∈
      (if u < v then [(u,v,false),(u,v,true)].filter
        (fun e : ParityReach.Edge => confirms (packet ((f,vocabulary f),u)) v e.2.2) else [])
    rw [ite_eq_left order]
    exact List.mem_filter.mpr ⟨by cases b <;> simp,hit⟩

theorem extract_live : HornPair.ExtractionLive extract := by
  rintro f ⟨u,v,b⟩ h
  obtain ⟨left,right,order,_⟩ := extract_spec.mp h
  exact ⟨CNF.mem_distinctVars.mp left,CNF.mem_distinctVars.mp right,order⟩

theorem extract_sound : HornPair.ExtractionSound extract := by
  rintro f a model ⟨u,v,b⟩ found
  have observed := (extract_spec.mp found).2.2.2
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp observed
  change (a u ^^ a v) = b
  cases atRoot : a u
  · have view : (f.restrict u false).eval a = true := by rw [CNF.eval_restrict_of_eq atRoot,model]
    have atV : a v = b := collect_sound view _ (List.contains_iff_mem.mp left)
    simp only [atV,Bool.false_xor]
  · have view : (f.restrict u true).eval a = true := by rw [CNF.eval_restrict_of_eq atRoot,model]
    have atV : a v = !b := collect_sound view _ (List.contains_iff_mem.mp right)
    rw [atV]
    cases b <;> rfl

def narrow (f : CNF Nat) : CNF Nat :=
  let es := extract f
  if es.isEmpty then f else HornPair.clean (HornPair.quotientWith f es)

theorem narrow_of_empty {f : CNF Nat} (none : extract f = []) : narrow f = f := by simp [narrow,none]

theorem narrow_sat (f : CNF Nat) : (narrow f).Satisfiable ↔ f.Satisfiable := by
  by_cases empty : (extract f).isEmpty = true
  · simp [narrow,empty]
  have dedup : (narrow f).Satisfiable ↔ (HornPair.quotientWith f (extract f)).Satisfiable := by
    rw [narrow,ite_eq_right empty]
    exact exists_congr (fun a => by rw [HornPair.clean_eval])
  exact dedup.trans (HornPair.quotientWith_sat (fun a => extract_sound f a))

theorem narrow_strict {f : CNF Nat} (nontrivial : extract f ≠ []) : (narrow f).numVars < f.numVars := by
  rw [narrow,ite_eq_right (fun h => nontrivial (List.isEmpty_iff.mp h))]
  exact HornPair.cleanQuotientWith_strict (extract := extract) extract_live nontrivial

theorem narrow_width {f : CNF Nat} {w : Nat} (width : ∀ r ∈ f,r.length ≤ w) :
    ∀ r ∈ narrow f,r.length ≤ w := by
  by_cases empty : (extract f).isEmpty = true
  · simpa only [narrow,ite_eq_left empty] using width
  · simpa only [narrow,ite_eq_right empty] using
      HornPair.clean_width _ w (HornPair.quotientWith_width f (extract f) w width)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases
