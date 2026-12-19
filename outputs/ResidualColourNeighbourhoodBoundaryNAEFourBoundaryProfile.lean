import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryReplacement

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover discover_mem catalogue_ready catalogue_closed)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open SameScopeTrim (value)

set_option maxRecDepth 19800
set_option maxHeartbeats 6900000

abbrev Pins := Nat × Nat × Nat × Nat
abbrev Phase := Bool × Bool × Bool
abbrev Query := Formula × Pins

def pinNames (p : Pins) : Names := [p.1,p.2.1,p.2.2.1,p.2.2.2]

def ordered (p : Pins) : Bool :=
  decide (p.1 < p.2.1) && decide (p.2.1 < p.2.2.1) && decide (p.2.2.1 < p.2.2.2)

theorem ordered_iff (p : Pins) :
    ordered p = true ↔ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 := by
  simp [ordered,and_assoc]

theorem pins_nodup {p : Pins} (sorted : ordered p = true) : (pinNames p).Nodup := by
  obtain ⟨ab,bc,cd⟩ := (ordered_iff p).mp sorted
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  simp [pinNames,Nat.ne_of_lt ab,Nat.ne_of_lt bc,Nat.ne_of_lt cd,Nat.ne_of_lt ac,
    Nat.ne_of_lt bd,Nat.ne_of_lt ad]

def hidden (q : Query) : Trim.Query :=
  (q.1,q.1.distinctVars.filter fun x => !(pinNames q.2).contains x)

def regions (q : Query) : List Names := discover (hidden q)

def selected (q : Query) : List Names := (regions q).filter OneBoundary.fits

def privateNames (ns : List Names) : Names := ns.flatten.dedup

theorem mem_private {ns : List Names} {v : Nat} : v ∈ privateNames ns ↔ ∃ s ∈ ns, v ∈ s := by
  simp [privateNames,List.mem_flatten]

theorem hidden_exact (q : Query) (v : Nat) :
    v ∈ (hidden q).2 ↔ v ∈ q.1.distinctVars ∧ v ∉ pinNames q.2 := by
  simp [hidden]

theorem region_private {q : Query} {s : Names} (used : s ∈ regions q) {v : Nat} (inS : v ∈ s) :
    v ∈ q.1.vars ∧ v ∉ pinNames q.2 := by
  have active := Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp used) inS)
  exact ⟨CNF.mem_distinctVars.mp active.1,((hidden_exact q v).mp active.2).2⟩

theorem selected_private {q : Query} {s : List Names} (allKnown : s ⊆ regions q)
    {v : Nat} (inS : v ∈ privateNames s) : v ∈ q.1.vars ∧ v ∉ pinNames q.2 := by
  obtain ⟨r,seen,has⟩ := mem_private.mp inS
  exact region_private (allKnown seen) has

theorem arm_names {q : Query} {s : Names} (listed : s ∈ regions q) {v : Nat}
    (live : v ∈ (localRows q.1 s).vars) : v ∈ pinNames q.2 ∨ v ∈ s := by
  by_cases pinned : v ∈ pinNames q.2
  · exact .inl pinned
  · obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp live
    have permit : v ∈ (hidden q).2 := (hidden_exact q v).mpr
      ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp used).1,b,hit⟩),pinned⟩
    exact .inr (catalogue_closed (discover_mem.mp listed) r used (v,b) hit permit)

private theorem regions_agree {q : Query} {s t : Names} (hs : s ∈ regions q) (ht : t ∈ regions q)
    {v : Nat} (inS : v ∈ s) (inT : v ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready (hidden q)) (discover_mem.mp hs) (discover_mem.mp ht) inS inT

def phase (p : Pins) (a : Nat → Bool) : Phase :=
  (a p.1 ^^ a p.2.1,a p.1 ^^ a p.2.2.1,a p.1 ^^ a p.2.2.2)

def atPhase (f : Formula) (p : Pins) (b : Phase) : Prop :=
  ∃ a : Nat → Bool, f.evalNAE a = true ∧ phase p a = b

def evenPhase (b : Phase) : Bool := !((b.1 ^^ b.2.1) ^^ b.2.2)

theorem even_port_phase (p : Pins) (extra : Names) (a : Nat → Bool) :
    even (portValues (pinNames p ++ extra) a) = evenPhase (phase p a) := by
  cases hx : a p.1 <;> cases hy : a p.2.1 <;> cases hz : a p.2.2.1 <;> cases hw : a p.2.2.2 <;>
    simp [even,portValues,pinNames,label,evenPhase,phase,hx,hy,hz,hw]

theorem phase_pins_exact (f : Formula) (p : Pins) (a : Nat → Bool) :
    atPhase f p (phase p a) ↔
      ∃ b : Nat → Bool, f.evalNAE b = true ∧ ∀ x ∈ pinNames p, b x = a x := by
  constructor
  · rintro ⟨b,model,same⟩
    let c (x : Nat) := b x ^^ (b p.1 ^^ a p.1)
    have valid : f.evalNAE c = true := by
      cases h : b p.1 ^^ a p.1 <;> simpa [c,h] using model
    have align (x : Nat) (bc : (b p.1 ^^ b x) = (a p.1 ^^ a x)) : c x = a x := by
      cases hb : b p.1 <;> cases ha : a p.1 <;> simp_all [c]
    refine ⟨c,valid,fun x inPins => ?_⟩
    rcases (by simpa [pinNames] using inPins :
      x = p.1 ∨ x = p.2.1 ∨ x = p.2.2.1 ∨ x = p.2.2.2) with rfl | rfl | rfl | rfl
    · exact align _ (by simp)
    · exact align _ (congrArg Prod.fst same)
    · exact align _ (congrArg (fun w => w.2.1) same)
    · exact align _ (congrArg (fun w => w.2.2) same)
  · rintro ⟨b,model,align⟩
    have hx := align p.1 (by simp [pinNames])
    have hy := align p.2.1 (by simp [pinNames])
    have hz := align p.2.2.1 (by simp [pinNames])
    have hw := align p.2.2.2 (by simp [pinNames])
    exact ⟨b,model,by simp [phase,hx,hy,hz,hw]⟩

theorem arms_exact (q : Query) (ns : List Names) (listed : ns ⊆ regions q) (a : Nat → Bool) :
    (∀ s ∈ ns, atPhase (localRows q.1 s) q.2 (phase q.2 a)) ↔
      ∃ b : Nat → Bool, (∀ x ∉ privateNames ns, b x = a x) ∧ (localRows q.1 (privateNames ns)).evalNAE b = true := by
  classical
  constructor
  · intro expected
    have witness (s : Names) (hs : s ∈ ns) :
        ∃ b : Nat → Bool, (localRows q.1 s).evalNAE b = true ∧ ∀ x ∈ pinNames q.2, b x = a x :=
      (phase_pins_exact ..).mp (expected s hs)
    let model (s : Names) (hs : s ∈ ns) := (witness s hs).choose
    let result (x : Nat) := if h : ∃ s ∈ ns, x ∈ s then model h.choose h.choose_spec.1 x else a x
    have off (x : Nat) (away : x ∉ privateNames ns) : result x = a x :=
      dite_eq_right (fun h => away (mem_private.mpr h))
    have agrees (s : Names) (hs : s ∈ ns) {x : Nat} (live : x ∈ (localRows q.1 s).vars) :
        result x = model s hs x := by
      rcases arm_names (listed hs) live with atPort | inside
      · rw [off _ (fun visible => (selected_private listed visible).2 atPort)]
        exact ((witness s hs).choose_spec.2 x atPort).symm
      · have loc : ∃ t ∈ ns, x ∈ t := ⟨s,hs,inside⟩
        have equal := regions_agree (listed loc.choose_spec.1) (listed hs) loc.choose_spec.2 inside
        change (if h : ∃ t ∈ ns, x ∈ t then model h.choose h.choose_spec.1 x else a x) = _
        rw [dite_eq_left loc]
        simp only [equal]
    refine ⟨result,off,(models_iff ..).mpr (fun r used => ?_)⟩
    obtain ⟨source,l,inRow,near⟩ := mem_local.mp used
    obtain ⟨s,hs,inS⟩ := mem_private.mp near
    have localGood : (localRows q.1 s).evalNAE result = true :=
      (CNF.evalNAE_congr (fun _ live => agrees s hs live)).trans (witness s hs).choose_spec.1
    exact (models_iff ..).mp localGood r (mem_local.mpr ⟨source,l,inRow,inS⟩)
  · rintro ⟨b,agrees,model⟩ s hs
    apply (phase_pins_exact ..).mpr
    refine ⟨b,(models_iff ..).mpr (fun r used => ?_),fun x pin => ?_⟩
    · obtain ⟨source,l,inRow,near⟩ := mem_local.mp used
      exact (models_iff ..).mp model r (mem_local.mpr ⟨source,l,inRow,mem_private.mpr ⟨s,hs,near⟩⟩)
    · exact agrees x (fun inside => (selected_private listed inside).2 pin)

def assignment (p : Pins) (s : Names) (b : Phase) (w : List Bool) (v : Nat) : Bool :=
  if v == p.1 then false else if v == p.2.1 then b.1 else if v == p.2.2.1 then b.2.1
  else if v == p.2.2.2 then b.2.2 else value s w v

def wordAccepts (q : Query) (s : Names) (b : Phase) (w : List Bool) : Bool :=
  (localRows q.1 s).evalNAE (assignment q.2 s b w)

def armAccepts (q : Query) (s : Names) (b : Phase) : Bool :=
  (assignments 8 s).any (wordAccepts q s b)

theorem arm_accepts_exact {q : Query} {s : Names} (sorted : ordered q.2 = true)
    (listed : s ∈ regions q) (small : OneBoundary.fits s = true) (b : Phase) :
    armAccepts q s b = true ↔ atPhase (localRows q.1 s) q.2 b := by
  obtain ⟨ab,bc,cd⟩ := (ordered_iff q.2).mp sorted
  have values (w : List Bool) : assignment q.2 s b w q.2.1 = false ∧
      assignment q.2 s b w q.2.2.1 = b.1 ∧ assignment q.2 s b w q.2.2.2.1 = b.2.1 ∧
      assignment q.2 s b w q.2.2.2.2 = b.2.2 := by
    simp [assignment,beq_iff_eq,Nat.ne_of_gt ab,Nat.ne_of_gt bc,Nat.ne_of_gt cd,
      Nat.ne_of_gt (ab.trans bc),Nat.ne_of_gt (bc.trans cd),Nat.ne_of_gt (ab.trans (bc.trans cd))]
  have wordPhase (w : List Bool) : phase q.2 (assignment q.2 s b w) = b := by
    obtain ⟨hx,hy,hz,hw⟩ := values w
    simp [phase,hx,hy,hz,hw]
  constructor
  · intro yes
    obtain ⟨w,_,valid⟩ := List.any_eq_true.mp yes
    exact ⟨assignment q.2 s b w,valid,wordPhase w⟩
  · intro yes
    obtain ⟨a,model,align⟩ := (phase_pins_exact ..).mp ((wordPhase []).symm ▸ yes)
    obtain ⟨hx,hy,hz,hw⟩ := values []
    obtain ⟨wx,wy,wz,ww⟩ := values (s.map a)
    apply List.any_eq_true.mpr
    refine ⟨s.map a,?_,?_⟩
    · rw [assignments_of_fits (of_decide_eq_true small),mem_bitWords,List.length_map]
    · apply (CNF.evalNAE_congr ?_).trans model
      intro v used
      rcases arm_names listed used with pinned | inside
      · rcases (by simpa [pinNames] using pinned :
          v = q.2.1 ∨ v = q.2.2.1 ∨ v = q.2.2.2.1 ∨ v = q.2.2.2.2) with rfl | rfl | rfl | rfl
        · exact (wx.trans hx.symm).trans (align _ (by simp [pinNames])).symm
        · exact (wy.trans hy.symm).trans (align _ (by simp [pinNames])).symm
        · exact (wz.trans hz.symm).trans (align _ (by simp [pinNames])).symm
        · exact (ww.trans hw.symm).trans (align _ (by simp [pinNames])).symm
      · have away := (region_private listed inside).2
        simp only [pinNames,List.mem_cons,List.not_mem_nil,or_false,not_or] at away
        simp [assignment,value,beq_iff_eq,away,List.idxOf_lt_length_iff.mpr inside]

def permits (q : Query) (ns : List Names) (b : Phase) : Bool :=
  ns.all (fun s => armAccepts q s b)

def phases : List Phase :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem mem_phases (p : Phase) : p ∈ phases := by
  obtain ⟨a,b,c⟩ := p
  cases a <;> cases b <;> cases c <;> decide

def realizesMask (q : Query) (ns : List Names) (target : Phase → Bool) : Bool :=
  phases.all (fun p => permits q ns p == target p)

theorem realizesMask_exact {q : Query} {ns : List Names} {target : Phase → Bool}
    (check : realizesMask q ns target = true) (b : Phase) : permits q ns b = target b :=
  beq_iff_eq.mp (List.all_eq_true.mp check b (mem_phases b))

theorem permits_projects {q : Query} (sorted : ordered q.2 = true) (a : Nat → Bool) :
    permits q (selected q) (phase q.2 a) = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ privateNames (selected q), b x = a x) ∧
        (localRows q.1 (privateNames (selected q))).evalNAE b = true := by
  have members (s : Names) (seen : s ∈ selected q) := List.mem_filter.mp seen
  rw [permits,List.all_eq_true]
  exact (forall_congr' (fun s => forall_congr' (fun seen =>
    arm_accepts_exact sorted (members s seen).1 (members s seen).2 _))).trans
    (arms_exact q _ (fun s seen => (members s seen).1) a)

theorem mask_even_realizes {q : Query} (sorted : ordered q.2 = true)
    (good : realizesMask q (selected q) evenPhase = true) (extra : Names) :
    RealizesEven q.1 (privateNames (selected q)) (pinNames q.2 ++ extra) := by
  intro a
  rw [even_port_phase,← realizesMask_exact good]
  exact permits_projects sorted a

theorem empty_mask_unsat {q : Query} (sorted : ordered q.2 = true)
    (empty : realizesMask q (selected q) (fun _ => false) = true) : ¬ q.1.NAESatisfiable := by
  rintro ⟨a,model⟩
  have localGood : (localRows q.1 (privateNames (selected q))).evalNAE a = true :=
    (models_iff ..).mpr (fun r used => (models_iff ..).mp model r (mem_local.mp used).1)
  have impossible := (permits_projects sorted a).mpr ⟨a,fun _ _ => rfl,localGood⟩
  rw [realizesMask_exact empty] at impossible
  exact Bool.noConfusion impossible

#print axioms even_port_phase
#print axioms phase_pins_exact
#print axioms arms_exact
#print axioms arm_accepts_exact
#print axioms permits_projects
#print axioms mask_even_realizes
#print axioms empty_mask_unsat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary
