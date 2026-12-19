import ResidualWidePairCapacity
import ResidualProbeTrace

/-! Recognize identical short denials before building their residual path
graphs. A separate shared binary oracle answers already impossible denials. -/
namespace CanonicalResidual.WidePairSupport.CachedDenials

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width check_model)
open TwoClauseConsequences (candidates candidates_exact denial)
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def key : Clause Nat → Clause Nat
  | [l,r] => if l.1 = r.1 then [l] else if l.1 < r.1 then [l,r] else [r,l]
  | q => q

private theorem literal_removed {f : CNF Nat} {v : Nat} {b : Bool} {c : Clause Nat}
    (hc : c ∈ f.restrict v b) {l : Lit} (hl : l ∈ c) : l.1 ≠ v := by
  obtain ⟨r,_,absent,rfl⟩ := CNF.mem_restrict.mp hc
  obtain ⟨present,keep⟩ := List.mem_filter.mp hl
  rcases l with ⟨u,s⟩
  intro same
  change u = v at same
  subst u
  cases b <;> cases s <;> simp_all

private theorem restrict_same (f : CNF Nat) (v : Nat) (a b : Bool) :
    (f.restrict v a).restrict v b = f.restrict v a := by
  let reduced := f.restrict v a
  have remove (r : Clause Nat) (hr : r ∈ reduced) (s : Bool) : (v,s) ∉ r := fun used =>
    literal_removed hr used rfl
  have members : reduced.filter (fun r => decide ((v,b) ∉ r)) = reduced :=
    List.filter_eq_self.mpr fun r hr => decide_eq_true (remove r hr b)
  change (reduced.filter (fun r => decide ((v,b) ∉ r))).map
    (fun r => r.filter (fun l => decide (l ≠ (v,!b)))) = reduced
  rw [members]
  conv_rhs => rw [← List.map_id reduced]
  apply List.map_congr_left
  intro r hr
  exact List.filter_eq_self.mpr fun l hl => decide_eq_true fun eq => remove r hr (!b) (eq ▸ hl)

theorem restrict_key (f : CNF Nat) (q : Clause Nat) :
    f.restrictList (denial (key q)) = f.restrictList (denial q) := by
  rcases q with _ | ⟨l,_ | ⟨r,_ | ⟨s,rest⟩⟩⟩
  · rfl
  · rfl
  · by_cases same : l.1 = r.1
    · obtain ⟨v,a⟩ := l
      obtain ⟨w,b⟩ := r
      change v = w at same
      subst w
      simpa [key,denial,CNF.restrictList_cons,Std.Sat.Literal.negate] using (restrict_same f v (!a) (!b)).symm
    · by_cases order : l.1 < r.1
      · simp [key,same,order]
      · simpa [key,same,order,denial,CNF.restrictList_cons,Std.Sat.Literal.negate] using
          (Probe.restrict_comm f (Ne.symm same) (!r.2) (!l.2))
  · rfl

theorem learns_key (f : CNF Nat) (q : Clause Nat) :
    WidePairSupport.learns f (key q) = WidePairSupport.learns f q := by
  simp only [WidePairSupport.learns,restrict_key]

private theorem key_distinct {q : Clause Nat} (small : q.length ≤ 2) :
    (denial (key q)).Pairwise (fun l r => l.1 ≠ r.1) := by
  rcases q with _ | ⟨l,_ | ⟨r,_ | ⟨s,rest⟩⟩⟩
  · simp [key,denial]
  · simp [key,denial]
  · by_cases same : l.1 = r.1
    · simp [key,same,denial]
    · by_cases order : l.1 < r.1
      · simp [key,same,order,denial,Std.Sat.Literal.negate]
      · simp [key,same,Ne.symm same,order,denial,Std.Sat.Literal.negate]
  · simp at small

private theorem assignment_holds {ps : Clause Nat} (distinct : ps.Pairwise (fun l r => l.1 ≠ r.1))
    (a : Nat → Bool) {l : Lit} (hl : l ∈ ps) : CNF.applyAssignList ps a l.1 = l.2 := by
  induction ps with
  | nil => simp at hl
  | cons r rest ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp distinct
    rw [CNF.applyAssignList_cons]
    rcases List.mem_cons.mp hl with rfl | old
    · simp
    · rw [Function.update_of_ne (apart l old).symm]
      exact ih tail old

private theorem restrictList_mono {f g : CNF Nat} (sub : f ⊆ g) (p : Clause Nat) :
    f.restrictList p ⊆ g.restrictList p := by
  induction p generalizing f g with
  | nil => exact sub
  | cons l rest ih =>
    rw [CNF.restrictList_cons,CNF.restrictList_cons]
    exact ih (Probe.restrict_mono sub l.1 l.2)

private theorem restrictList_thin {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (p : Clause Nat) :
    ∀ r ∈ f.restrictList p,r.length ≤ 2 := by
  induction p generalizing f with
  | nil => exact thin
  | cons l rest ih =>
    rw [CNF.restrictList_cons]
    apply ih
    intro r hr
    obtain ⟨old,hOld,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact (List.length_filter_le ..).trans (thin old hOld)

def viable (o : GuardImplicationTable.Oracle) (q : Clause Nat) : Bool :=
  ProjectedPins.Shared.check o (denial q)

theorem base_shortcut {f : CNF Nat} {q : Clause Nat}
    (distinct : (denial q).Pairwise (fun l r => l.1 ≠ r.1))
    (dead : viable (GuardImplicationTable.build (base f)) q = false) : WidePairSupport.learns f q = true := by
  let restricted := f.restrictList (denial q)
  let stripped := restricted.restrictList (sourceUnits restricted)
  let b := (base f).restrictList (denial q)
  let c := b.restrictList (sourceUnits restricted)
  have included : b ⊆ restricted := restrictList_mono (fun _ hr => (List.mem_filter.mp hr).1) _
  have sub : c ⊆ stripped := restrictList_mono included _
  have width : ∀ r ∈ c,r.length ≤ 2 :=
    restrictList_thin (restrictList_thin (base_width f) (denial q)) (sourceUnits restricted)
  have within : c ⊆ base stripped := fun r hr => List.mem_filter.mpr ⟨sub hr,decide_eq_true (width r hr)⟩
  have impossible : ¬ (base stripped).Satisfiable := by
    rintro ⟨a,model⟩
    have yes : c.eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (within hr)
    change (b.restrictList (sourceUnits restricted)).eval a = true at yes
    rw [CNF.eval_restrictList] at yes
    change ((base f).restrictList (denial q)).eval (CNF.applyAssignList (sourceUnits restricted) a) = true at yes
    rw [CNF.eval_restrictList] at yes
    have query : viable (GuardImplicationTable.build (base f)) q = true :=
      (check_model (base_width f) (denial q)).mpr ⟨_,yes,fun _ => assignment_holds distinct _⟩
    exact Bool.false_ne_true (dead.symm.trans query)
  have empty : (GuardImplicationTable.build (base stripped)).1 = true :=
    (GuardImplicationTable.conflict_exact (base_width stripped)).mpr impossible
  change rejects stripped = true
  simp [rejects,prepare,empty]

def keys (f : CNF Nat) : CNF Nat := ((candidates f).map key).dedup

def answer (f : CNF Nat) (o : GuardImplicationTable.Oracle) (p : Clause Nat) : Bool :=
  if viable o p then WidePairSupport.learns f p else true

def liveKeys (f : CNF Nat) : CNF Nat :=
  let frame := GuardImplicationTable.build (base f)
  (keys f).filter (viable frame)

def hits (f : CNF Nat) : CNF Nat :=
  let frame := GuardImplicationTable.build (base f)
  (keys f).filter (answer f frame)

def learned (f : CNF Nat) : CNF Nat :=
  let seen := hits f
  (candidates f).filter (fun q => seen.contains (key q))

theorem hits_nodup (f : CNF Nat) : (hits f).Nodup := (List.nodup_dedup _).filter _

theorem hits_exact {f : CNF Nat} {p : Clause Nat} (offered : p ∈ keys f) :
    p ∈ hits f ↔ WidePairSupport.learns f p = true := by
  have former := List.mem_dedup.mp offered
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp former
  have small := (candidates_exact.mp hq).1
  by_cases check : viable (GuardImplicationTable.build (base f)) (key q) = true
  · simp [hits,offered,answer,check]
  · have rejected := base_shortcut (key_distinct small) (Bool.eq_false_iff.mpr check)
    simp [hits,offered,answer,check,rejected]

theorem learned_eq (f : CNF Nat) : learned f = WidePairSupport.learned f := by
  unfold learned WidePairSupport.learned
  apply List.filter_congr
  intro q hq
  have offered : key q ∈ keys f := List.mem_dedup.mpr (List.mem_map_of_mem hq)
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans ((hits_exact offered).trans
    (by rw [learns_key])))

def enrich (f : CNF Nat) : CNF Nat := f ++ learned f

theorem enrich_eq (f : CNF Nat) : enrich f = WidePairSupport.enrich f := by simp [enrich,WidePairSupport.enrich,learned_eq]

def afterInspect (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (TwoWideBinaryClosure.Cached.decideCNF k cap (enrich f)).orElse fun _ =>
    TwoWideBinaryClosure.Cached.decideCNF k cap f

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (Capacity.inspect f).orElse fun _ => afterInspect k cap f

theorem decideCNF_eq (k cap : Nat) (f : CNF Nat) : decideCNF k cap f = Capacity.decideCNF k cap f := by
  unfold decideCNF afterInspect Capacity.decideCNF Capacity.afterInspect
  rw [enrich_eq]

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (h : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := Capacity.decideCNF_exact ((decideCNF_eq k cap f).symm.trans h)

end CanonicalResidual.WidePairSupport.CachedDenials
