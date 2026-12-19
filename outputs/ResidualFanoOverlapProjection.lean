import ResidualFanoOverlapSeed

/-! Project a matched family in one block, using its common anchor value. -/
namespace CanonicalResidual.NAE.FanoIndex.Overlap

open Cslib.Logic.PL
open Projection (inside ports packet hasRow matchRow_exact boundary equations triangles)
open ProjectionWidth.CommonQuotient (rows rows_eval)

set_option maxHeartbeats 1100000

def headSite (ss : List Site) : Site := ss.headD ((0,0,0),0,0,0,0)

def packetBank (ss : List Site) : CNF Nat := ss.flatMap packet

def exterior (q : CNF Nat × List Site) : CNF Nat := q.1.filter fun r => !hasRow (packetBank q.2,r)

def portBank (ss : List Site) : List Nat := ss.flatMap ports

def hiddenBy (q : CNF Nat × List Site) : List Nat :=
  ((q.2.flatMap inside).dedup).filter fun x => !(portBank q.2).contains x && !q.1.vars.contains x

def link (u v : Nat) : CNF Nat := if u = v then [] else rows u v false

theorem link_exact (a : Nat → Bool) (u v : Nat) : (link u v).eval a = true ↔ a u = a v := by
  by_cases same : u = v
  · subst v
    simp [link,CNF.eval_nil]
  · simp only [link,same,ite_false,rows_eval]
    cases a v <;> rfl

def projected (p : List Site × List Nat) : CNF Nat :=
  let u := anchor (headSite p.1)
  p.1.flatMap fun s => link u (anchor s) ++ boundary (s,p.2)

def replace (q : CNF Nat × List Site) : CNF Nat :=
  let outside := exterior q
  outside ++ projected (q.2,hiddenBy (outside,q.2))

private theorem open_port {q : CNF Nat × List Site} {s : Site} (hs : s ∈ q.2)
    {x : Nat} (hx : x ∈ ports s) : x ∉ hiddenBy q := by
  have inside : x ∈ portBank q.2 := List.mem_flatMap.mpr ⟨s,hs,hx⟩
  simp [hiddenBy,inside]

private theorem open_exterior {q : CNF Nat × List Site} {x : Nat} (h : x ∈ q.1.vars) :
    x ∉ hiddenBy q := by simp [hiddenBy,h]

private theorem anchor_in (s : Site) : anchor s ∈ ports s := by simp [ports]

private theorem group_head_mem {ss : List Site} {s : Site} (seen : s ∈ ss) : headSite ss ∈ ss := by
  cases ss <;> simp_all [headSite]

theorem projected_exact (ss : List Site) (hidden : List Nat) (a : Nat → Bool)
    (same : ∀ s ∈ ss, s.1 = (headSite ss).1) (openPorts : ∀ s ∈ ss, ∀ x ∈ ports s, x ∉ hidden) :
    (projected (ss,hidden)).eval a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ hidden,b x = a x) ∧ ∀ s ∈ ss,(packet s).eval b = true := by
  simp only [projected,CNF.eval_flatMap_eq_true_iff,CNF.eval_append,Bool.and_eq_true,link_exact]
  constructor
  · intro holds
    let b (x : Nat) := if x ∈ hidden then !a (anchor (headSite ss)) else a x
    have agree (x : Nat) (hx : x ∉ hidden) : b x = a x := by simp [b,hx]
    refine ⟨b,agree,?_⟩
    intro s hs
    obtain ⟨joined,available⟩ := holds s hs
    obtain ⟨equalities,pairs⟩ := (Projection.boundary_pairs s hidden a).mp available
    apply (packet_pairs s b).mpr
    have root := agree _ (openPorts s hs _ (anchor_in s))
    have second := agree s.2.2.2.1 (openPorts s hs _ (by simp [ports]))
    have third := agree s.2.2.2.2 (openPorts s hs _ (by simp [ports]))
    have portsEqual := (Projection.equations_exact s a).mp equalities
    refine ⟨(Projection.equations_exact _ _).mpr
      ⟨root.trans (portsEqual.1.trans second.symm),root.trans (portsEqual.2.trans third.symm)⟩,?_⟩
    intro t listed
    by_cases hx : t.2.1 ∈ hidden
    · left
      rw [root,← joined]
      simp [b,hx]
    by_cases hy : t.2.2 ∈ hidden
    · right
      rw [root,← joined]
      simp [b,hy]
    have openPair : t ∈ Projection.survivors (s,hidden) := List.mem_filter.mpr ⟨listed,by simp [hx,hy]⟩
    rw [root,agree _ hx,agree _ hy]
    exact pairs t openPair
  · rintro ⟨b,agree,models⟩ s hs
    have first := group_head_mem hs
    have tied := common_seed_equal (same s hs) (models _ first) (models _ hs)
    refine ⟨?_,(Projection.boundary_exact _ _ _ (openPorts s hs)).mpr ⟨b,agree,models s hs⟩⟩
    exact (agree _ (openPorts _ first _ (anchor_in _))).symm.trans
      (tied.trans (agree _ (openPorts _ hs _ (anchor_in _))))

theorem split_exact {f : CNF Nat} {ss : List Site} (checked : ∀ s ∈ ss,
    valid (index (GlobalCut.recover f),s) = true) (a : Nat → Bool) :
    f.eval a = true ↔ (exterior (f,ss)).eval a = true ∧ ∀ s ∈ ss,(packet s).eval a = true := by
  constructor
  · intro model
    exact ⟨(CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1),
      fun s hs => checked_packet (checked s hs) model⟩
  · rintro ⟨outside,models⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases hit : hasRow (packetBank ss,r) with
    | false =>
      exact (CNF.eval_eq_true_iff ..).mp outside r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩)
    | true =>
      obtain ⟨c,used,eq⟩ := List.any_eq_true.mp hit
      obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp used
      exact (matchRow_exact eq _).mp ((CNF.eval_eq_true_iff ..).mp (models s hs) c h)

theorem replace_exact {f : CNF Nat} {ss : List Site} (same : ∀ s ∈ ss,s.1 = (headSite ss).1)
    (checked : ∀ s ∈ ss,valid (index (GlobalCut.recover f),s) = true) (a : Nat → Bool) :
    (replace (f,ss)).eval a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ hiddenBy (exterior (f,ss),ss),b x = a x) ∧ f.eval b = true := by
  let rest := exterior (f,ss)
  let h := hiddenBy (rest,ss)
  change (rest ++ projected (ss,h)).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true,projected_exact ss h a same (fun _ hs _ hx => open_port hs hx)]
  have equality {b : Nat → Bool} (agree : ∀ x ∉ h,b x = a x) : rest.eval b = rest.eval a :=
    CNF.eval_congr (fun x hx => agree x (open_exterior hx))
  constructor
  · rintro ⟨tail,⟨b,agree,packs⟩⟩
    exact ⟨b,agree,(split_exact checked _).mpr ⟨(equality agree).trans tail,packs⟩⟩
  · rintro ⟨b,agree,model⟩
    obtain ⟨tail,packs⟩ := (split_exact checked _).mp model
    exact ⟨(equality agree).symm.trans tail,b,agree,packs⟩

def prepare (f : CNF Nat) : CNF Nat := (discover f).elim f (fun ss => replace (f,ss))

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  cases found : discover f with
  | none => simp [prepare,found]
  | some ss =>
    obtain ⟨seed,verified⟩ := discover_checked found
    have same : ∀ s ∈ ss,s.1 = (headSite ss).1 := by
      intro s hs
      exact (verified s hs).1.trans (verified _ (group_head_mem hs)).1.symm
    have exactAt (a : Nat → Bool) := replace_exact same (fun s hs => (verified s hs).2) a
    simp only [prepare,found,Option.elim_some]
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,_,lifted⟩ := (exactAt a).mp model
      exact ⟨b,lifted⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(exactAt a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

end CanonicalResidual.NAE.FanoIndex.Overlap
