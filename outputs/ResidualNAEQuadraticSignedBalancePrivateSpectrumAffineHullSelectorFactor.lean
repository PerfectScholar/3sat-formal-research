import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open Gram (Vector)
set_option maxHeartbeats 3000000

abbrev Domain := List Int
abbrev Work := Domain × Domain
abbrev Code := Int × Domain

def minimum (ds : Domain) : Option Int :=
  ds.find? fun x=>ds.all fun y=>decide (x≤y)

theorem minimum_sound (ds : Domain) (b : Int) (h : minimum ds=some b) :
    b∈ds ∧ ∀ z∈ds,b≤z := by
  unfold minimum at h
  have check := List.find?_some (p:=fun x=>ds.all fun y=>decide (x≤y)) h
  exact ⟨List.mem_of_find?_eq_some h,fun z zm=>of_decide_eq_true (List.all_eq_true.mp check z zm)⟩

theorem minimum_complete (ds : Domain) (b : Int) (mem : b∈ds)
    (below : ∀ z∈ds,b≤z) : minimum ds=some b := by
  cases h : minimum ds with
  | none =>
    have absent := List.find?_eq_none.mp (show ds.find? _=none from h) b mem
    exact False.elim (absent (List.all_eq_true.mpr fun z zm=>decide_eq_true (below z zm)))
  | some x =>
    obtain ⟨xm,low⟩ := minimum_sound ds x h
    congr 1
    exact le_antisymm (low b mem) (below x xm)

def missing (ds known : Domain) : Domain := ds.filter fun x=> !(known.contains x)

theorem missing_exact (ds known : Domain) (x : Int) :
    x∈missing ds known↔x∈ds ∧ x∉known := by
  simp [missing]

def shift (w : Int) (xs : Domain) : Domain := xs.map fun z=>z+w

def sums (b : Int) : Domain→Domain
  | []=>[b]
  | w::ws=>sums b ws++shift w (sums b ws)

def weights (b : Int) (ps : Domain) : Domain := ps.map fun p=>p-b

def allowed (ds known extra : Domain) : Bool :=
  extra.all fun z=> ds.contains z && !(known.contains z)

theorem allowed_exact (ds known extra : Domain) :
    allowed ds known extra=true↔∀ z∈extra,z∈ds ∧ z∉known := by
  simp [allowed,List.all_eq_true]

def step (ds : Domain) (b : Int) (s : Work) : Work :=
  match minimum (missing ds s.1) with
  | none => s
  | some p =>
    let extra := shift (p-b) s.1
    if allowed ds s.1 extra then (s.1++extra,p::s.2) else s

def initial (b : Int) : Work := ([b],[])

def run (ds : Domain) (b : Int) : Work := (step ds b)^[ds.length] (initial b)

def full (ds known : Domain) : Bool := ds.all fun z=>known.contains z

def recognize (ds : Domain) : Option Code :=
  match minimum ds with
  | none=>none
  | some b =>
    let s := run ds b
    if full ds s.1 then some (b,weights b s.2) else none

structure Good (ds : Domain) (b : Int) (s : Work) : Prop where
  known : s.1=sums b (weights b s.2)
  distinct : s.1.Nodup
  inside : s.1⊆ds
  base : b∈s.1
  pivots : s.2⊆s.1
  unique : s.2.Nodup
  noBase : b∉s.2

theorem initial_good (ds : Domain) (b : Int) (mem : b∈ds) : Good ds b (initial b) := by
  constructor <;> simp [initial,sums,weights,mem]

theorem shift_nodup (w : Int) (xs : Domain) (h : xs.Nodup) : (shift w xs).Nodup := by
  apply List.Nodup.map
  · intro a c eq
    change a+w=c+w at eq
    omega
  · exact h

theorem step_good_bounded (ds outer : Domain) (b : Int) (s : Work)
    (scope : ds⊆outer) (h : Good outer b s) :
    Good outer b (step ds b s) := by
  unfold step
  split
  · exact h
  · rename_i p hp
    dsimp only
    split
    · rename_i yes
      have checks := (allowed_exact ds s.1 (shift (p-b) s.1)).mp yes
      have fresh := (missing_exact ds s.1 p).mp (minimum_sound _ _ hp).1
      have pivotNew : p∈shift (p-b) s.1 := List.mem_map.mpr ⟨b,h.base,by omega⟩
      constructor
      · change s.1++shift (p-b) s.1=sums b (weights b (p::s.2))
        change s.1++shift (p-b) s.1=sums b ((p-b)::weights b s.2)
        rw [sums]
        rw [←show s.1=sums b (weights b s.2) from h.known]
      · apply List.nodup_append.mpr
        exact ⟨h.distinct,shift_nodup _ _ h.distinct,fun x xm y ym eq=>(checks y ym).2 (eq ▸ xm)⟩
      · intro z zm
        rcases List.mem_append.mp zm with old|new
        · exact h.inside old
        · exact scope (checks z new).1
      · exact List.mem_append_left _ h.base
      · intro z zm
        rcases List.mem_cons.mp zm with rfl|old
        · exact List.mem_append_right _ pivotNew
        · exact List.mem_append_left _ (h.pivots old)
      · exact List.nodup_cons.mpr ⟨fun q=>fresh.2 (h.pivots q),h.unique⟩
      · intro bm
        rcases List.mem_cons.mp bm with eq|old
        · exact fresh.2 (eq ▸ h.base)
        · exact h.noBase old
    · exact h

theorem step_good (ds : Domain) (b : Int) (s : Work) (h : Good ds b s) :
    Good ds b (step ds b s) :=
  step_good_bounded ds ds b s (fun _ h=>h) h

theorem iterate_good (ds : Domain) (b : Int) (n : Nat) (mem : b∈ds) :
    Good ds b ((step ds b)^[n] (initial b)) := by
  induction n with
  | zero => exact initial_good ds b mem
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_good ds b _ ih

theorem iterate_bounded (ds : Domain) (b : Int) (n : Nat) :
    Good (b::ds) b ((step ds b)^[n] (initial b)) := by
  induction n with
  | zero => exact initial_good _ _ List.mem_cons_self
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_good_bounded ds (b::ds) b _ (fun _ h=>List.mem_cons_of_mem _ h) ih

theorem sums_length (b : Int) (ws : Domain) : (sums b ws).length=2^ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [sums,shift,ih,pow_succ,Nat.mul_two]

theorem recognize_exact (ds : Domain) (b : Int) (ws : Domain) (h : recognize ds=some (b,ws)) :
    (∀ z,z∈ds↔z∈sums b ws) ∧ (sums b ws).Nodup := by
  unfold recognize at h
  split at h
  · contradiction
  · rename_i a ha
    dsimp only at h
    split at h
    · rename_i yes
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have good := iterate_good ds a ds.length (minimum_sound ds a ha).1
      change Good ds a (run ds a) at good
      have known := good.known
      rw [←known]
      exact ⟨fun z=>⟨fun m=>List.contains_iff_mem.mp (List.all_eq_true.mp yes z m),fun m=>good.inside m⟩,good.distinct⟩
    · contradiction

theorem recognize_card (ds : Domain) (b : Int) (ws : Domain) (h : recognize ds=some (b,ws)) :
    ds.dedup.length=2^ws.length := by
  obtain ⟨fit,nd⟩ := recognize_exact ds b ws h
  rw [←sums_length b ws]
  apply Nat.le_antisymm
  · exact List.Nodup.length_le_of_subset (List.nodup_dedup _) (fun z zm=>(fit z).mp (List.mem_dedup.mp zm))
  · exact List.Nodup.length_le_of_subset nd (fun z zm=>List.mem_dedup.mpr ((fit z).mpr zm))

theorem recognize_pos (ds : Domain) (b : Int) (ws : Domain) (h : recognize ds=some (b,ws)) :
    ∀ w∈ws,0<w := by
  unfold recognize at h
  split at h
  · contradiction
  · rename_i a ha
    dsimp only at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have low := minimum_sound ds a ha
      have g := iterate_good ds a ds.length low.1
      change Good ds a (run ds a) at g
      intro w wm
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp wm
      have bp : a≤p := low.2 p (g.inside (g.pivots pm))
      have ne : p≠a := fun eq=>g.noBase (eq ▸ pm)
      omega
    · contradiction

#print axioms minimum_sound
#print axioms minimum_complete
#print axioms step_good
#print axioms iterate_good
#print axioms iterate_bounded
#print axioms sums_length
#print axioms recognize_exact
#print axioms recognize_card
#print axioms recognize_pos

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

