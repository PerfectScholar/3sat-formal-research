import ResidualMandatorySupportRegionsErase

namespace CanonicalResidual.SeedAutarky.OmissionGraph.Regions

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open ReciprocalAutarky (bad_mem)

set_option maxHeartbeats 1050000

theorem forcedByOppositeRows {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {u v w : Nat} {b p q : Bool} (uv : u ≠ v) (uw : u ≠ w)
    {r s : Clause Nat} (hr : r ∈ f) (hs : s ∈ f)
    (first : r.Perm [(u,!b),(v,p),(w,true)])
    (second : s.Perm [(u,!b),(v,q),(w,false)]) :
    allows (starReport f (u,b)) [v] = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,model⟩ := (star_report_exact width (u,b) [v]).mp yes
  have pin (t : Bool) (c : Bool) {r : Clause Nat} (hr : r ∈ f)
      (order : r.Perm [(u,!b),(v,c),(w,t)]) : a w = t := by
    have adverse : r ∈ ReciprocalAutarky.bad f (u,b) := by
      apply bad_mem.mpr
      refine ⟨hr,order.mem_iff.mpr (by simp [Std.Sat.Literal.negate]),?_⟩
      intro wrong
      have h := order.mem_iff.mp wrong
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with wrong | same | same
      · have bit : b = !b := wrong.2
        cases b <;> cases bit
      · exact uv same.1
      · exact uw same.1
    have row : (r.filter (fun l => l.1 != u)) ∈ star f (u,b) := List.mem_map_of_mem adverse
    obtain ⟨l,hl,retained,good⟩ := (cut_eval ..).mp model _ row
    have orig := order.mem_iff.mp (List.mem_filter.mp hl).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at orig
    rcases orig with rfl | rfl | rfl
    · exact ((bne_iff_ne.mp (List.mem_filter.mp hl).2) rfl).elim
    · exact (retained List.mem_cons_self).elim
    · exact (Literal.eval_eq_true_iff ..).mp good
  have left := pin true p hr first
  have right := pin false q hs second
  rw [left] at right
  contradiction

def core (i : Nat) : Nat := 2*i
def home (v : Nat) : Nat := 2*v+1

def maskRow (i : Nat) (phase tag : Bool) : Clause Nat :=
  [(core i,!phase),(core (i+1),phase),(1,tag)]

def group (i : Nat) : CNF Nat :=
  [maskRow i false false,maskRow i false true,maskRow i true false,maskRow i true true]

def masks (k : Nat) : CNF Nat := (List.range (k+1)).flatMap group

def pad (k : Nat) (f : CNF Nat) : CNF Nat := f.relabel home ++ masks k

def coreNames (k : Nat) : Names := (List.range (k+2)).map core

private theorem coreNames_iff {k n : Nat} : n ∈ coreNames k ↔ ∃ i ≤ k+1,n = core i := by
  simp only [coreNames,List.mem_map,List.mem_range]
  exact ⟨fun ⟨i,lt,eq⟩ => ⟨i,by omega,eq.symm⟩,fun ⟨i,le,eq⟩ => ⟨i,by omega,eq.symm⟩⟩

private theorem masks_case {k : Nat} {r : Clause Nat} (h : r ∈ masks k) :
    ∃ i < k+1,∃ b c,r = maskRow i b c := by
  obtain ⟨i,bound,localRow⟩ := List.mem_flatMap.mp h
  refine ⟨i,List.mem_range.mp bound,?_⟩
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at localRow
  rcases localRow with rfl | rfl | rfl | rfl
  · exact ⟨false,false,rfl⟩
  · exact ⟨false,true,rfl⟩
  · exact ⟨true,false,rfl⟩
  · exact ⟨true,true,rfl⟩

private theorem row_mem {k i : Nat} (bound : i < k+1) (f : CNF Nat) (b c : Bool) :
    maskRow i b c ∈ pad k f := by
  apply List.mem_append_right _
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr bound,by cases b <;> cases c <;> simp [group]⟩

private theorem pad_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (k : Nat) :
    ∀ r ∈ pad k f,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with original | added
  · obtain ⟨raw,inSource,rfl⟩ := List.mem_map.mp original
    simpa using width raw inSource
  · obtain ⟨i,_,b,c,rfl⟩ := masks_case added
    exact le_rfl

private theorem coreLive {k : Nat} (f : CNF Nat) {i : Nat} (hi : i ≤ k+1) :
    core i ∈ (pad k f).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  by_cases hasNext : i < k+1
  · exact CNF.mem_vars.mpr ⟨_,row_mem hasNext f false false,true,by simp [maskRow]⟩
  · have eq : i = k+1 := by omega
    subst i
    exact CNF.mem_vars.mpr ⟨_,row_mem (Nat.lt_succ_self k) f true false,true,by simp [maskRow]⟩

private theorem neighbors {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {k i : Nat} (hi : i < k+1) :
    reaches (setup (pad k f)) (core i) (core (i+1)) = true ∧
      reaches (setup (pad k f)) (core (i+1)) (core i) = true := by
  have left := coreLive (k := k) f (i := i) (by omega)
  have right := coreLive (k := k) f (i := i+1) (by omega)
  have apart : core i ≠ core (i+1) := by unfold core; omega
  have off (b : Bool) : allows (starReport (pad k f) (core i,b)) [core (i+1)] = false :=
    forcedByOppositeRows (pad_width width k) apart (by unfold core; omega)
      (row_mem hi f b true) (row_mem hi f b false) (List.Perm.refl _) (List.Perm.refl _)
  have back (b : Bool) : allows (starReport (pad k f) (core (i+1),b)) [core i] = false := by
    have perm (t : Bool) :
        (maskRow i (!b) t).Perm [(core (i+1),!b),(core i,b),(1,t)] := by
      simpa [maskRow] using (List.Perm.swap (core (i+1),!b) (core i,b) [(1,t)])
    exact forcedByOppositeRows (pad_width width k) (Ne.symm apart) (by unfold core; omega)
      (row_mem hi f (!b) true) (row_mem hi f (!b) false) (perm true) (perm false)
  constructor
  · apply reaches_arc left right
    unfold requires
    rw [lookup_catalog (p := (core i,false)) (CNF.mem_distinctVars.mp left),
      lookup_catalog (p := (core i,true)) (CNF.mem_distinctVars.mp left),off false,off true]
    rfl
  · apply reaches_arc right left
    unfold requires
    rw [lookup_catalog (p := (core (i+1),false)) (CNF.mem_distinctVars.mp right),
      lookup_catalog (p := (core (i+1),true)) (CNF.mem_distinctVars.mp right),back false,back true]
    rfl

theorem core_reaches {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {k i : Nat} (hi : i ≤ k+1) :
    reaches (setup (pad k f)) (core 0) (core i) = true ∧
      reaches (setup (pad k f)) (core i) (core 0) = true := by
  induction i with
  | zero => exact ⟨reaches_id ..,reaches_id ..⟩
  | succ i ih =>
    obtain ⟨there,back⟩ := ih (by omega)
    obtain ⟨next,prev⟩ := neighbors width (k := k) (i := i) (by omega)
    exact ⟨reaches_trans there next,reaches_trans prev back⟩

private theorem known_autarky (k : Nat) (f : CNF Nat) :
    Autarky (pad k f) (coreNames k).toFinset (fun _ => true) := by
  intro r hr contact
  rcases List.mem_append.mp hr with original | added
  · obtain ⟨raw,_,rfl⟩ := List.mem_map.mp original
    obtain ⟨l,hl,chosen⟩ := contact
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨i,_,eq⟩ := coreNames_iff.mp (List.mem_toFinset.mp chosen)
    change home p.1 = core i at eq
    unfold core home at eq
    omega
  · obtain ⟨i,hi,b,c,rfl⟩ := masks_case added
    cases b
    · exact ⟨(core i,true),by simp [maskRow],List.mem_toFinset.mpr
        (coreNames_iff.mpr ⟨i,by omega,rfl⟩),rfl⟩
    · exact ⟨(core (i+1),true),by simp [maskRow],List.mem_toFinset.mpr
        (coreNames_iff.mpr ⟨i+1,by omega,rfl⟩),rfl⟩

theorem root_names {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (k n : Nat) :
    n ∈ region (setup (pad k f)) (core 0) ↔ n ∈ coreNames k := by
  constructor
  · intro used
    have start : core 0 ∈ (coreNames k).toFinset := List.mem_toFinset.mpr
      (coreNames_iff.mpr ⟨0,by omega,rfl⟩)
    exact List.mem_toFinset.mp (region_forced (pad_width width k) (known_autarky k f) start used)
  · intro used
    obtain ⟨i,hi,rfl⟩ := coreNames_iff.mp used
    exact region_mem.mpr ⟨coreLive f hi,(core_reaches width hi).1⟩

theorem root_admitted {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (k : Nat) :
    admitted (pad k f) (region (setup (pad k f)) (core 0)) = true := by
  let ns := region (setup (pad k f)) (core 0)
  have namesEq : ns.toFinset = (coreNames k).toFinset := by
    ext n
    simp only [List.mem_toFinset]
    exact root_names width k n
  apply (admitted_exact ..).mpr
  refine ⟨?_,fun _ => true,namesEq.symm ▸ known_autarky k f⟩
  intro r h
  obtain ⟨source,used,rfl⟩ := List.mem_map.mp h
  have touched := (UniformAutarky.touches_iff ..).mp (List.mem_filter.mp used).2
  rcases List.mem_append.mp (List.mem_filter.mp used).1 with prev | extra
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp prev
    obtain ⟨l,here,chosen⟩ := touched
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp here
    rw [namesEq] at chosen
    obtain ⟨j,_,eq⟩ := coreNames_iff.mp (List.mem_toFinset.mp chosen)
    change home x.1 = core j at eq
    unfold core home at eq
    omega
  · obtain ⟨i,hi,b,c,rfl⟩ := masks_case extra
    have anchor : 1 ∉ ns := by
      intro present
      obtain ⟨j,_,eq⟩ := coreNames_iff.mp ((root_names width k _).mp present)
      unfold core at eq
      omega
    have off : ns.contains 1 = false := Bool.eq_false_iff.mpr (fun h => anchor (List.contains_iff_mem.mp h))
    have reduced : (maskRow i b c).filter (fun l => ns.contains l.1) =
        ([(core i,!b),(core (i+1),b)] : Clause Nat).filter (fun l => ns.contains l.1) := by
      simp only [maskRow,List.filter_cons,off,Bool.false_eq_true,ite_false,List.filter_nil]
    change ((maskRow i b c).filter (fun l => ns.contains l.1)).length ≤ 2
    rw [reduced]
    exact List.length_filter_le ..

theorem masks_removed {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (k : Nat) :
    ∀ r ∈ erase (pad k f),r ∈ f.relabel home := by
  let ns := region (setup (pad k f)) (core 0)
  have theRegion : ns ∈ regions (setup (pad k f)) := mem_regions.mpr ⟨_,coreLive f (by omega),rfl⟩
  have chosen : ns ∈ accepted (pad k f) := List.mem_filter.mpr ⟨theRegion,root_admitted width k⟩
  intro r retained
  obtain ⟨was,safe⟩ := UniformAutarky.mem_erase.mp retained
  rcases List.mem_append.mp was with orig | extra
  · exact orig
  · obtain ⟨i,hi,b,c,rfl⟩ := masks_case extra
    have mandatory : core i ∈ ns := (root_names width k _).mpr (coreNames_iff.mpr ⟨i,by omega,rfl⟩)
    have erased : core i ∈ domain (pad k f) := List.mem_flatten.mpr ⟨ns,chosen,mandatory⟩
    exact (safe (core i,!b) (by simp [maskRow]) (List.mem_toFinset.mpr erased)).elim

end CanonicalResidual.SeedAutarky.OmissionGraph.Regions
