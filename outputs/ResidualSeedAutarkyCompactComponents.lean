import ResidualSeedAutarkyCompactScan
import ResidualAffineBoundarySyndrome

namespace CanonicalResidual.SeedAutarky.Compact.Components

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (Autarky rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_cover parts_apart Apart)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

theorem frame_zero (f : CNF Nat) : (frame f).eval (fun _ => false) = true := by
  rw [frame_model]
  exact (compile_eval f _).mpr ⟨by simp,by simp⟩

private theorem same_part {bs : List (CNF Nat)} (apart : Apart bs)
    {g h : CNF Nat} (hg : g ∈ bs) (hh : h ∈ bs)
    {v : Nat} (left : v ∈ g.vars) (right : v ∈ h.vars) : g = h := by
  induction bs with
  | nil => contradiction
  | cons p ps ih =>
    have sep := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp hg with rfl | later <;> rcases List.mem_cons.mp hh with rfl | other
    · rfl
    · exact ((List.disjoint_left.mp (sep.1 _ other)) left right).elim
    · exact ((List.disjoint_left.mp (sep.1 _ later)) right left).elim
    · exact ih sep.2 later other

theorem part_eq_of_shared {f g h : CNF Nat} (hg : g ∈ parts f) (hh : h ∈ parts f)
    {v : Nat} (left : v ∈ g.vars) (right : v ∈ h.vars) : g = h :=
  same_part (parts_apart f) hg hh left right

theorem frame_has_mutex {f : CNF Nat} {v : Nat} (seen : v ∈ f.vars) : mutex v ∈ frame f := by
  have row : mutex v ∈ compile f := List.mem_append_left _
    (List.mem_map_of_mem (CNF.mem_distinctVars.mpr seen))
  have binary : mutex v ∈ ImplicationCover.base (compile f) := List.mem_filter.mpr ⟨row,rfl⟩
  have persists (n : Nat) :
      mutex v ∈ ImplicationCover.base ((ClauseMinimum.stage)^[n] (compile f)) := by
    induction n with
    | zero => exact binary
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ClauseMinimum.base_grows _ ih
  unfold frame
  rw [ClauseMinimum.normalize_iterate]
  exact (List.mem_filter.mp (persists _)).1

theorem part_owns_both {f g : CNF Nat} (part : g ∈ parts (frame f)) {v : Nat}
    (seen : v ∈ f.vars) {b : Bool} (side : rail (v,b) ∈ g.vars) (s : Bool) :
    rail (v,s) ∈ g.vars := by
  obtain ⟨h,hp,row⟩ := List.mem_flatten.mp ((parts_cover (frame f)).mem_iff.mpr (frame_has_mutex seen))
  have each (t : Bool) : rail (v,t) ∈ CNF.vars h := by
    refine CNF.mem_vars.mpr ⟨mutex v,row,false,?_⟩
    cases t <;> simp [mutex]
  have eq := part_eq_of_shared part hp side (each b)
  rw [eq]
  exact each s

theorem exists_owner {f : CNF Nat} {v : Nat} (seen : v ∈ f.vars) :
    ∃ g ∈ parts (frame f), rail (v,true) ∈ g.vars := by
  obtain ⟨g,hg,row⟩ := List.mem_flatten.mp ((parts_cover (frame f)).mem_iff.mpr (frame_has_mutex seen))
  exact ⟨g,hg,CNF.mem_vars.mpr ⟨mutex v,row,false,by simp [mutex]⟩⟩

def extend (g : CNF Nat) (c : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ g.vars then c v else false

theorem extend_model {f g : CNF Nat} (zero : f.eval (fun _ => false) = true) (part : g ∈ parts f) {c : Nat → Bool}
    (model : g.eval c = true) : f.eval (extend g c) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨h,hp,inside⟩ := List.mem_flatten.mp ((parts_cover f).mem_iff.mpr hr)
  by_cases eq : h = g
  · subst h
    have agree := Clause.eval_congr (σ := extend g c) (τ := c) (fun l hl =>
      ite_eq_left (CNF.mem_vars.mpr ⟨r,inside,l.2,hl⟩))
    exact agree.trans ((CNF.eval_eq_true_iff ..).mp model r inside)
  · have agree := Clause.eval_congr (σ := extend g c) (τ := fun _ => false) (fun l hl =>
      ite_eq_right (fun used : l.1 ∈ g.vars =>
        eq (part_eq_of_shared hp part (CNF.mem_vars.mpr ⟨r,inside,l.2,hl⟩) used)))
    exact agree.trans ((CNF.eval_eq_true_iff ..).mp zero r hr)

theorem project_model {f g : CNF Nat} (part : g ∈ parts f) {c : Nat → Bool}
    (model : f.eval c = true) : g.eval c = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r ((parts_cover f).mem_iff.mp
      (List.mem_flatten.mpr ⟨g,part,hr⟩))

theorem extend_frame {f g : CNF Nat} (part : g ∈ parts (frame f)) {c : Nat → Bool}
    (model : g.eval c = true) : (frame f).eval (extend g c) = true :=
  extend_model (frame_zero f) part model

theorem project_frame {f g : CNF Nat} (part : g ∈ parts (frame f)) {c : Nat → Bool}
    (model : (frame f).eval c = true) : g.eval c = true :=
  project_model part model

theorem possible_local_model {g : CNF Nat} (binary : ClauseMinimum.narrow g = true) (v : Nat) :
    possible (GuardImplicationTable.build g) v = true ↔
      ∃ b : Bool, ∃ c : Nat → Bool, g.eval c = true ∧ c (rail (v,b)) = true := by
  have width := (ClauseMinimum.narrow_exact g).mp binary
  rw [possible,Bool.or_eq_true,live_model width,live_model width]
  constructor
  · rintro (⟨c,hc,win⟩ | ⟨c,hc,win⟩)
    · exact ⟨true,c,hc,win⟩
    · exact ⟨false,c,hc,win⟩
  · rintro ⟨b,c,hc,win⟩
    cases b
    · exact Or.inr ⟨c,hc,win⟩
    · exact Or.inl ⟨c,hc,win⟩

theorem possible_of_autarky {f g : CNF Nat} (part : g ∈ parts (frame f))
    (binary : ClauseMinimum.narrow g = true) {d : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f d a) {v : Nat} (member : v ∈ d) :
    possible (GuardImplicationTable.build g) v = true := by
  obtain ⟨c,model,marks⟩ := encode_autarky safe
  exact (possible_local_model binary v).mpr
    ⟨a v,c,project_frame part ((frame_model f c).trans model),(marks (v,a v)).mpr ⟨member,rfl⟩⟩

def Attainable (g : CNF Nat) (v : Nat) : Prop :=
  ∃ b : Bool, ∃ c : Nat → Bool, g.eval c = true ∧ c (rail (v,b)) = true

def LocallyPossible (f : CNF Nat) (accepts : CNF Nat → Prop) (v : Nat) : Prop :=
  v ∈ f.vars ∧ ∃ g ∈ parts (frame f), accepts g ∧ rail (v,true) ∈ g.vars ∧ Attainable g v

theorem local_certificate {f : CNF Nat} {names : List Nat} {accepts : CNF Nat → Prop}
    (recognizes : ∀ v, v ∈ names ↔ LocallyPossible f accepts v) {v : Nat} (hit : v ∈ names) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ names.toFinset ∧ Autarky f d a := by
  obtain ⟨live,g,hg,small,owned,b,c,hc,chosen⟩ := (recognizes v).mp hit
  let joined := extend g c
  have model : (compile f).eval joined = true :=
    (frame_model f joined).symm.trans (extend_frame hg hc)
  have signed : joined (rail (v,b)) = true :=
    (ite_eq_left (part_owns_both hg live owned b)).trans chosen
  refine ⟨decoded f joined,value joined,(decoded_mark model live signed).1,?_,decode_autarky model⟩
  intro w used
  obtain ⟨source,marked⟩ := Finset.mem_filter.mp used
  obtain ⟨s,on⟩ : ∃ s : Bool, joined (rail (w,s)) = true := by
    rcases marked with yesW | noW
    · exact ⟨true,yesW⟩
    · exact ⟨false,noW⟩
  have here : rail (w,s) ∈ g.vars := by
    by_contra outside
    have off : joined (rail (w,s)) = false := ite_eq_right outside
    exact Bool.false_ne_true (off.symm.trans on)
  have liveW := List.mem_toFinset.mp source
  exact List.mem_toFinset.mpr ((recognizes w).mpr
    ⟨liveW,g,hg,small,part_owns_both hg liveW here true,s,c,hc,(ite_eq_left here).symm.trans on⟩)

theorem erase_seed_sat {f : CNF Nat} {names : List Nat}
    (certified : ∀ v ∈ names, ∃ (d : Finset Nat) (a : Nat → Bool),
      v ∈ d ∧ d ⊆ names.toFinset ∧ Autarky f d a) :
    (UniformAutarky.erase names (SeedAutarky.step f)).Satisfiable ↔ f.Satisfiable := by
  have covered (v : Nat) (hv : v ∈ names) : ∃ p : ReciprocalAutarky.Certificate,
      v ∈ p.1 ∧ p.1 ⊆ names ∧ Autarky (SeedAutarky.step f) p.1.toFinset p.2 := by
    obtain ⟨d,a,member,within,safe⟩ := certified v hv
    refine ⟨(d.toList,a),Finset.mem_toList.mpr member,fun u hu => ?_,?_⟩
    · exact List.mem_toFinset.mp (within (Finset.mem_toList.mp hu))
    · have inherits : Autarky (SeedAutarky.step f) d a :=
        fun r hr => safe r ((SeedAutarky.step_sublist f).subset hr)
      simpa using inherits
  have models := ReciprocalAutarky.erase_covered_exact covered
  have same : (UniformAutarky.erase names (SeedAutarky.step f)).Satisfiable ↔
      (SeedAutarky.step f).Satisfiable :=
    ⟨fun ⟨a,h⟩ => let ⟨b,m,_⟩ := (models a).mp h; ⟨b,m⟩,
      fun ⟨a,m⟩ => ⟨a,(models a).mpr ⟨a,m,fun _ _ => rfl⟩⟩⟩
  exact same.trans (SeedAutarky.step_sat f)

#print axioms frame_zero
#print axioms frame_has_mutex
#print axioms part_owns_both
#print axioms extend_model
#print axioms project_model
#print axioms extend_frame
#print axioms possible_of_autarky
#print axioms local_certificate
#print axioms erase_seed_sat

end CanonicalResidual.SeedAutarky.Compact.Components
