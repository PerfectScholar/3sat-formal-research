import ResidualBinaryJoinedDeniedStarsGatedImage

namespace CanonicalResidual.BinaryJoinedDeniedStars.GatedImage

open Cslib.Logic.PL Cslib.Complexity
open BinaryHeadBundles (Head)
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxRecDepth 19500
set_option maxHeartbeats 1850000

def head : Head := ((0,true),(1,true))

def marker : Row := [(0,true),(1,true),(2,true)]

def payload (f : Rows) : Rows := (LinearEncoding.encode (guarded f)).relabel (·+2)

def image (f : Rows) : Rows := marker :: payload f

theorem payload_linear (f : Rows) : HornPair.LinearThree (payload f) :=
  LinearEncoding.relabel_linear (LinearEncoding.encode_linear _) (fun _ _ eq => Nat.add_right_cancel eq)

private theorem payload_name {f : Rows} {r : Row} (used : r ∈ payload f) {v : Nat}
    (hit : v ∈ support r) : 2 ≤ v := by
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨l,atL,name⟩ := support_mem.mp hit
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp atL
  change old.1 + 2 = v at name
  omega

theorem payload_fresh (f : Rows) {v : Nat} (early : v < 2) : v ∉ (payload f).vars := by
  intro used
  obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp used
  have large := payload_name hr (support_mem.mpr ⟨(v,b),hit,rfl⟩)
  omega

private theorem marker_support : support marker = ({0,1,2} : Finset Nat) := by decide +kernel

private theorem marker_overlap {f : Rows} {r : Row} (used : r ∈ payload f) :
    ((support marker) ∩ (support r)).card ≤ 1 := by
  apply (Finset.card_le_card (t := ({2} : Finset Nat)) ?_).trans (by decide)
  intro v hv
  obtain ⟨mark,inside⟩ := Finset.mem_inter.mp hv
  have after := payload_name used inside
  simp only [marker_support,Finset.mem_insert,Finset.mem_singleton] at mark
  simp only [Finset.mem_singleton]
  omega

theorem image_linear (f : Rows) : HornPair.LinearThree (image f) := by
  constructor
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | tail
    · decide +kernel
    · exact (payload_linear f).1 _ tail
  · intro r hr s hs distinct
    rcases List.mem_cons.mp hr with rfl | first <;> rcases List.mem_cons.mp hs with rfl | last
    · exact (distinct rfl).elim
    · exact marker_overlap last
    · rw [Finset.inter_comm]
      exact marker_overlap first
    · exact (payload_linear f).2 _ first _ last distinct

@[simp] private theorem marker_eval (a : Nat → Bool) :
    marker.eval a = (a 0 || (a 1 || a 2)) := by
  simp [marker,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem payload_phase (f : Rows) (z : Bool) :
    (∃ a : Nat → Bool, a 2 = z ∧ (payload f).eval a = true) ↔ z = false ∨ f ∈ ThreeSAT := by
  rw [← guard_phase f z]
  constructor
  · rintro ⟨a,atZ,model⟩
    rw [payload,CNF.eval_relabel] at model
    refine ⟨(a ∘ (·+2)) ∘ LinearEncoding.original,atZ,?_⟩
    exact LinearEncoding.project_model (guarded_width f) model
  · rintro ⟨a,atZ,model⟩
    obtain ⟨b,good,eq⟩ := LinearEncoding.lift_model (guarded_width f) model
    let out (v : Nat) := b (v-2)
    have recover : out ∘ (·+2) = b := by funext v; simp [out]
    refine ⟨out,?_,?_⟩
    · exact (congrFun eq 0).trans atZ
    · rwa [payload,CNF.eval_relabel,recover]

theorem image_phase (f : Rows) (x y : Bool) :
    (∃ a : Nat → Bool,a 0 = x ∧ a 1 = y ∧ (image f).eval a = true) ↔
      x = true ∨ y = true ∨ f ∈ ThreeSAT := by
  constructor
  · rintro ⟨a,atX,atY,yes⟩
    have both : marker.eval a = true ∧ (payload f).eval a = true :=
      Bool.and_eq_true_iff.mp yes
    by_cases offX : x = false
    · by_cases offY : y = false
      · have onZ : a 2 = true := by simpa [atX,atY,offX,offY] using both.1
        exact .inr (.inr (((payload_phase f true).mp ⟨a,onZ,both.2⟩).resolve_left (by decide)))
      · exact .inr (.inl (Bool.eq_true_of_not_eq_false offY))
    · exact .inl (Bool.eq_true_of_not_eq_false offX)
  · intro possible
    let z := !(x || y)
    have ok : z = false ∨ f ∈ ThreeSAT := by
      rcases possible with x' | y' | sat
      · exact .inl (by simp [z,x'])
      · exact .inl (by simp [z,y'])
      · exact .inr sat
    obtain ⟨a,atZ,good⟩ := (payload_phase f z).mpr ok
    let out := Function.update (Function.update a 1 y) 0 x
    have value (v : Nat) (bound : 2 ≤ v) : out v = a v := by
      simp only [out,Function.update_of_ne (show v ≠ 0 by omega),Function.update_of_ne (show v ≠ 1 by omega)]
    have atX : out 0 = x := Function.update_self ..
    have atY : out 1 = y := by simp [out]
    have other : out 2 = z := (value 2 (by decide)).trans atZ
    have payGood := (CNF.eval_congr
      (fun v hv => value v (by by_contra! small; exact payload_fresh f small hv))).trans good
    refine ⟨out,atX,atY,?_⟩
    change (marker.eval out && (payload f).eval out) = true
    rw [marker_eval,atX,atY,other,payGood]
    cases x <;> cases y <;> rfl

theorem image_sat (f : Rows) : (image f).Satisfiable := by
  obtain ⟨a,_,_,good⟩ := (image_phase f true false).mpr (.inl rfl)
  exact ⟨a,good⟩

def ImpliesHead (f : Rows) : Prop :=
  ∀ a : Nat → Bool,f.eval a = true → (BinaryHeadBundles.clause head).eval a = true

theorem image_head_iff (f : Rows) : ImpliesHead (image f) ↔ f ∉ ThreeSAT := by
  have ev (a : Nat → Bool) : (BinaryHeadBundles.clause head).eval a = (a 0 || a 1) := by
    simp [head,BinaryHeadBundles.clause,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  constructor
  · intro all sat
    obtain ⟨a,atX,atY,good⟩ := (image_phase f false false).mpr (.inr (.inr sat))
    have headTrue := all a good
    simp [ev,atX,atY] at headTrue
  · intro ns a model
    by_cases atX : a 0 = true
    · simp [ev,atX]
    · by_cases atY : a 1 = true
      · simp [ev,atY]
      · have phase := (image_phase f false false).mp
          ⟨a,Bool.eq_false_of_not_eq_true atX,Bool.eq_false_of_not_eq_true atY,model⟩
        exact (ns (by simpa using phase)).elim

#print axioms image_linear
#print axioms payload_phase
#print axioms image_phase
#print axioms image_sat
#print axioms image_head_iff

end CanonicalResidual.BinaryJoinedDeniedStars.GatedImage
