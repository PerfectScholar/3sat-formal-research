import ResidualColourPaletteBoundaryGateComponents
import ResidualClosedComponentWords
import ResidualCNFPinHallProjection

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Interface

open Cslib.Logic.PL
open CanonicalResidual.TwoTerminal (localRows mem_local)
open CanonicalResidual.CNFPinHall (pinRows pinRows_exact)
open BoundaryStates (Fits)
open CanonicalResidual.ClosedComponentSqueeze (assignments assignments_of_fits assignments_count)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open CanonicalResidual.SameScopeTrim (value)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Names := List Nat
abbrev Word := List Bool
abbrev Region := Input × Names
abbrev Entry := Clause Nat × Option Bool
abbrev Prepared := Input × CNF Nat × List Names
abbrev Frame := CNF Nat × List Entry

def routing (q : Input) : Input :=
  (q.1,q.2.distinctVars.map fun x => [(x,true)])

def covers (b : Names) (r : Clause Nat) : Bool := r.all fun l => b.contains l.1

def internal (ss : List Names) (r : Clause Nat) : Bool :=
  !r.isEmpty && ss.any fun b => covers b r

def prepare (q : Input) : Prepared :=
  let ss := Components.sites (routing q)
  ((q.1,q.2.filter (internal ss)),q.2.filter (fun r => !internal ss r),ss)

def ports (bridge : CNF Nat) (b : Names) : Names := bridge.distinctVars.filter b.contains

def region (p : Prepared) (b : Names) : Region := (Components.slice p.1 b,ports p.2.1 b)

def regions (p : Prepared) : List Region := p.2.2.map (region p)

def pins (ns : Names) (w : Word) : Clause Nat := ns.map fun x => (x,value ns w x)

def pinInput (p : Input) (word : Clause Nat) : Input := (p.1,p.2 ++ pinRows word)

def inspect (r : Region) : List Entry :=
  (assignments 2 r.2).map fun w =>
    let code := pins r.2 w
    (code,solve (pinInput r.1 code))

def frame (p : Prepared) : Frame := (p.2.1,(regions p).flatMap inspect)

def deny (r : Clause Nat) : Clause Nat := r.map flip

def lower (d : Frame) : CNF Nat :=
  d.1 ++ ((d.2.filter fun e => e.2 != some true).map fun e => deny e.1)

def upper (d : Frame) : CNF Nat :=
  d.1 ++ ((d.2.filter fun e => e.2 == some false).map fun e => deny e.1)

def fits (rs : List Region) : Bool := rs.all fun r => decide (r.2.length ≤ 2)

def decideFrame (d : Frame) : Option Bool :=
  if Cslib.Complexity.TwoSAT.solve (lower d) then some true
  else if Cslib.Complexity.TwoSAT.solve (upper d) then none else some false

def run (q : Input) : Option Bool :=
  if narrow q.2 then
    let p := prepare q
    if fits (regions p) then decideFrame (frame p) else none
  else none

def Agrees (b : Names) (u v : Nat → Bool) : Prop := ∀ x ∈ b,u x = v x

def Extends (q : Input) (a : Nat → Bool) : Prop :=
  ∃ d,Model q d ∧ Agrees (prepare q).2.1.distinctVars d a

private theorem covers_exact {b : Names} {r : Clause Nat} :
    covers b r = true ↔ ∀ l ∈ r,l.1 ∈ b := by
  simp [covers,List.all_eq_true]

private theorem internal_exact {ss : List Names} {r : Clause Nat} :
    internal ss r = true ↔ r ≠ [] ∧ ∃ b ∈ ss, ∀ l ∈ r,l.1 ∈ b := by
  simp [internal,Bool.and_eq_true,List.any_eq_true,covers_exact]

private theorem all_vars_have_region {q : Input} {l : Literal Nat} {c : Clause Nat}
    (hc : c ∈ q.2) (hl : l ∈ c) : ∃ b ∈ (prepare q).2.2,l.1 ∈ b := by
  have x : l.1 ∈ q.2.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)
  have row : [(l.1,true)] ∈ Components.support (routing q) :=
    List.mem_append_right _ (List.mem_map_of_mem x)
  exact Components.site_member row (l := (l.1,true)) List.mem_cons_self

private theorem local_context_closed {q : Input} {b : Names} (hb : b ∈ (prepare q).2.2)
    {c : Clause Nat} (hc : c ∈ localRows (prepare q).1.2 b) :
    ∀ l ∈ c,l.1 ∈ b := by
  obtain ⟨used,tag,seen,inside⟩ := mem_local.mp hc
  have kept : internal (prepare q).2.2 c = true := (List.mem_filter.mp used).2
  obtain ⟨_,d,hd,bound⟩ := internal_exact.mp kept
  have eq := Components.sites_same (q := routing q) hb hd inside (bound tag seen)
  exact eq.symm ▸ bound

private theorem ports_mem {f : CNF Nat} {b : Names} {x : Nat} :
    x ∈ ports f b ↔ x ∈ f.distinctVars ∧ x ∈ b := by
  simp [ports,List.mem_filter]

private theorem pinned_exact (p : Input) (word : Clause Nat) :
    Feasible (pinInput p word) ↔ ∃ a, Model p a ∧ Fits a word := by
  unfold Feasible
  apply exists_congr
  intro a
  simp only [Components.model_slots,pinInput,CNF.eval_append,Bool.and_eq_true,pinRows_exact]
  tauto

private theorem model_restrict {q : Input} {a : Nat → Bool} (m : Model q a) :
    Model (prepare q).1 a := by
  obtain ⟨ctx,slots⟩ := (Components.model_slots q a).mp m
  refine (Components.model_slots (prepare q).1 a).mpr ⟨?_,slots⟩
  exact (CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp ctx c (List.mem_filter.mp hc).1)

theorem local_model {q : Input} {a : Nat → Bool} (m : Model q a)
    {b : Names} (hb : b ∈ (prepare q).2.2) :
    ∃ d,Model (region (prepare q) b).1 d ∧ Agrees b d a :=
  Components.slice_agrees (fun _ hk _ ht => Components.slot_scope (q := routing q) hb hk ht)
    (fun _ hc => local_context_closed hb hc) (model_restrict m)

theorem combine_models {q : Input} {a : Nat → Bool}
    (base : (prepare q).2.1.eval a = true)
    (locals : ∀ b ∈ (prepare q).2.2,∃ d, Model (region (prepare q) b).1 d ∧
      Agrees (ports (prepare q).2.1 b) d a) : Extends q a := by
  classical
  choose witness good agreement using locals
  let owned (x : Nat) := ∃ b ∈ (prepare q).2.2, x ∈ b
  let d (x : Nat) := if h : owned x then witness h.choose h.choose_spec.1 x else a x
  have patch {b : Names} (s : b ∈ (prepare q).2.2) {x : Nat} (xIn : x ∈ b) : d x = witness b s x := by
    have own : owned x := ⟨b,s,xIn⟩
    have same := Components.sites_same (q := routing q) own.choose_spec.1 s own.choose_spec.2 xIn
    simp only [d,dite_eq_left own]
    congr 1
  have boundary : Agrees (prepare q).2.1.distinctVars d a := by
    intro x hx
    obtain ⟨c,hc,s,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hx)
    have old : c ∈ q.2 := (List.mem_filter.mp hc).1
    obtain ⟨b,hb,inside⟩ := all_vars_have_region old hl
    exact (patch hb inside).trans (agreement b hb _ (ports_mem.mpr ⟨hx,inside⟩))
  refine ⟨d,(Components.model_slots q d).mpr ⟨?_,?_⟩,boundary⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    by_cases kept : internal (prepare q).2.2 c = true
    · obtain ⟨nonempty,b,hb,scope⟩ := internal_exact.mp kept
      rcases c with _ | ⟨head,tail⟩
      · exact False.elim (nonempty rfl)
      have ht : head ∈ head::tail := List.mem_cons_self
      have localRow : head::tail ∈ (region (prepare q) b).1.2 :=
        List.mem_append_left _ (mem_local.mpr ⟨List.mem_filter.mpr ⟨hc,kept⟩,head,ht,scope head ht⟩)
      have pass := (CNF.eval_eq_true_iff ..).mp ((Components.model_slots ..).mp (good b hb)).1 _ localRow
      exact (Clause.eval_congr (fun l hl => patch hb (scope l hl))).trans pass
    · have rejected : (!internal (prepare q).2.2 c) = true := by
        simp only [Bool.eq_false_iff.mpr kept,Bool.not_false]
      have cross : c ∈ (prepare q).2.1 := List.mem_filter.mpr ⟨hc,rejected⟩
      apply (Clause.eval_congr (τ := a) (fun l hl => ?_)).trans ((CNF.eval_eq_true_iff ..).mp base c cross)
      have used : l.1 ∈ (prepare q).2.1.distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,cross,l.2,hl⟩)
      exact boundary l.1 used
  · intro k hk
    have row : Components.supportOf k ∈ Components.support (routing q) :=
      List.mem_append_left _ (List.mem_map_of_mem hk)
    have lhs : (Native.left k.2,true) ∈ Components.supportOf k := by simp [Components.supportOf]
    obtain ⟨b,hb,here⟩ := Components.site_member row lhs
    have use : Components.keep b k = true := List.contains_iff_mem.mpr here
    have member : k ∈ (region (prepare q) b).1.1.zipIdx := by
      simpa [region,Components.trimPacket,use] using
        Components.kept_slot (q := (prepare q).1) (b := b) hk
    have pass := ((Components.model_slots ..).mp (good b hb)).2 _ member
    exact (Components.slot_congr k (fun l hl =>
      patch hb ((Components.slot_scope (q := routing q) hb hk hl).mpr use))).mpr pass

private theorem code_fits (ns : Names) (w : Word) (a : Nat → Bool) :
    Fits a (pins ns w) ↔ Agrees ns a (value ns w) := by
  simp [Fits,pins,Agrees]

private theorem code_full (ns : Names) (a : Nat → Bool) (small : ns.length ≤ 2) :
    ns.map a ∈ assignments 2 ns ∧ Fits a (pins ns (ns.map a)) := by
  refine ⟨by rw [assignments_of_fits small,mem_bitWords,List.length_map],(code_fits ..).mpr ?_⟩
  intro x hx
  simp [value,List.idxOf_lt_length_iff.mpr hx]

private theorem denial_exact (word : Clause Nat) (a : Nat → Bool) :
    (deny word).eval a = true ↔ ¬ Fits a word := by
  classical
  have opposite (l : Literal Nat) : a (flip l).1 = (flip l).2 ↔ a l.1 ≠ l.2 := by
    rcases l with ⟨x,b⟩
    cases v : a x <;> cases b <;> simp [flip,v]
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,h⟩ good
    obtain ⟨code,listed,rfl⟩ := List.mem_map.mp hl
    exact (opposite code).mp h (good _ listed)
  · intro no
    by_contra none
    apply no
    intro l hl
    by_contra off
    exact none ⟨flip l,List.mem_map_of_mem hl,(opposite l).mpr off⟩

private theorem frame_entries {p : Prepared} {e : Entry} :
    e ∈ (frame p).2 ↔ ∃ b ∈ p.2.2, ∃ w ∈ assignments 2 (region p b).2,
      (pins (region p b).2 w,solve (pinInput (region p b).1 (pins (region p b).2 w))) = e := by
  simp only [frame,regions,inspect,List.mem_flatMap,List.mem_map,exists_exists_and_eq_and]

theorem reads_per_region {r : Region} (small : r.2.length ≤ 2) : (inspect r).length ≤ 4 := by
  rw [inspect,List.length_map,assignments_count small]
  exact Nat.pow_le_pow_right (by decide) small

theorem lower_extends {q : Input} {a : Nat → Bool} (small : fits (regions (prepare q)) = true)
    (ha : (lower (frame (prepare q))).eval a = true) : Extends q a := by
  have bridge : (prepare q).2.1.eval a = true := by
    rw [lower,CNF.eval_append,Bool.and_eq_true] at ha
    exact ha.1
  apply combine_models bridge
  intro b hb
  let r := region (prepare q) b
  obtain ⟨listed,wordFits⟩ := code_full r.2 a (by
    have used := List.all_eq_true.mp small r (List.mem_map_of_mem hb)
    exact of_decide_eq_true used)
  let h := pins r.2 (r.2.map a)
  let v := solve (pinInput r.1 h)
  have yes : v = some true := by
    by_contra no
    have listedPair : (h,v) ∈ (frame (prepare q)).2 := frame_entries.mpr ⟨b,hb,_,listed,rfl⟩
    have bad : deny h ∈ lower (frame (prepare q)) :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨listedPair,by simpa using no⟩))
    exact (denial_exact ..).mp ((CNF.eval_eq_true_iff ..).mp ha _ bad) wordFits
  obtain ⟨d,model,pinMatch⟩ := (pinned_exact ..).mp ((solve_exact yes).mp rfl)
  exact ⟨d,model,fun x hx => ((code_fits ..).mp pinMatch x hx).trans (((code_fits ..).mp wordFits x hx).symm)⟩

theorem upper_extends {q : Input} {a : Nat → Bool} :
    Extends q a → (upper (frame (prepare q))).eval a = true := by
  rintro ⟨g,model,orig⟩
  have ctx := (Components.model_slots q g).mp model |>.1
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  rcases List.mem_append.mp hc with bridge | denied
  · apply (Clause.eval_congr (τ := g) (fun l hl => ?_)).trans
      ((CNF.eval_eq_true_iff ..).mp ctx c (List.mem_filter.mp bridge).1)
    exact (orig l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,bridge,l.2,hl⟩))).symm
  obtain ⟨e,used,rfl⟩ := List.mem_map.mp denied
  obtain ⟨known,off⟩ := List.mem_filter.mp used
  obtain ⟨b,hb,w,_,rfl⟩ := frame_entries.mp known
  obtain ⟨d,dm,agree⟩ := local_model model hb
  apply (denial_exact ..).mpr
  intro falselyDenied
  have dFits : Fits d (pins (region (prepare q) b).2 w) := (code_fits ..).mpr
    (fun x hx => (agree x (ports_mem.mp hx).2).trans
      ((orig x (ports_mem.mp hx).1).trans ((code_fits ..).mp falselyDenied x hx)))
  have unsat := (solve_exact (beq_iff_eq.mp off)).mpr ((pinned_exact ..).mpr ⟨d,dm,dFits⟩)
  exact Bool.noConfusion unsat

theorem lower_sound (q : Input) (small : fits (regions (prepare q)) = true) :
    (lower (frame (prepare q))).Satisfiable → Feasible q := by
  rintro ⟨a,ha⟩
  obtain ⟨d,m,_⟩ := lower_extends small ha
  exact ⟨d,m⟩

theorem upper_complete (q : Input) : Feasible q → (upper (frame (prepare q))).Satisfiable := by
  rintro ⟨a,model⟩
  exact ⟨a,upper_extends ⟨a,model,fun _ _ => rfl⟩⟩

private theorem frame_width {q : Input} (narrowQ : narrow q.2 = true)
    (small : fits (regions (prepare q)) = true) :
    (∀ c ∈ lower (frame (prepare q)), c.length ≤ 2) ∧ (∀ c ∈ upper (frame (prepare q)), c.length ≤ 2) := by
  have outer (c : Clause Nat) (hc : c ∈ (frame (prepare q)).1) : c.length ≤ 2 :=
    (narrow_iff _).mp narrowQ c (List.mem_filter.mp hc).1
  have localBound (e : Entry) (used : e ∈ (frame (prepare q)).2) : (deny e.1).length ≤ 2 := by
    obtain ⟨b,hb,w,_,rfl⟩ := frame_entries.mp used
    have test := List.all_eq_true.mp small _ (List.mem_map_of_mem hb)
    simpa only [deny,List.length_map,pins] using (of_decide_eq_true test : (region (prepare q) b).2.length ≤ 2)
  constructor <;> intro c hc <;> rcases List.mem_append.mp hc with base | other
  · exact outer c base
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp other
    exact localBound e (List.mem_filter.mp he).1
  · exact outer c base
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp other
    exact localBound e (List.mem_filter.mp he).1

private theorem sat_iff_twoSAT {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 2) :
    Cslib.Complexity.TwoSAT.solve f = true ↔ f.Satisfiable := by
  rw [Cslib.Complexity.TwoSAT.solve_eq_true_iff_mem,Cslib.Complexity.mem_TwoSAT,and_iff_right width]

theorem run_exact {q : Input} {out : Bool} (found : run q = some out) :
    out = true ↔ Feasible q := by
  unfold run at found
  split at found
  next width =>
    dsimp only at found
    split at found
    next small =>
      have widths := frame_width width small
      unfold decideFrame at found
      split at found
      next yes =>
        cases found
        exact ⟨fun _ => lower_sound q small ((sat_iff_twoSAT widths.1).mp yes),fun _ => rfl⟩
      next _ =>
        split at found
        · cases found
        · rename_i reject
          cases found
          exact ⟨Bool.noConfusion,fun h => False.elim (reject ((sat_iff_twoSAT widths.2).mpr (upper_complete q h)))⟩
    next _ => cases found
  next _ => cases found

private theorem frames_eq {q : Input} (known : ∀ e ∈ (frame (prepare q)).2,e.2.isSome = true) :
    lower (frame (prepare q)) = upper (frame (prepare q)) := by
  unfold lower upper
  congr 2
  apply List.filter_congr
  intro e he
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (known e he)
  cases b <;> simp [hb]

theorem boundary_exact {q : Input} (small : fits (regions (prepare q)) = true)
    (known : ∀ e ∈ (frame (prepare q)).2,e.2.isSome = true) (a : Nat → Bool) :
    (upper (frame (prepare q))).eval a = true ↔ Extends q a := by
  refine ⟨fun yes => lower_extends small ?_,upper_extends⟩
  simpa only [frames_eq known] using yes

theorem run_total {q : Input} (width : narrow q.2 = true)
    (small : fits (regions (prepare q)) = true)
    (known : ∀ e ∈ (frame (prepare q)).2,e.2.isSome = true) :
    (run q).isSome = true := by
  rw [run,ite_eq_left width]
  dsimp only
  rw [ite_eq_left small,decideFrame,frames_eq known]
  split <;> simp_all

private theorem pin_ready {s : Input} {v : Nat} (h : Ready s v) (word : Clause Nat) :
    Ready (pinInput s word) v := by
  intro b p hp
  have take {a : Nat → Bool} (sat : (board (pinInput s word)).eval a = true) :
      (board s).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    apply (CNF.eval_eq_true_iff ..).mp sat
    rw [board,List.mem_append] at hc
    exact hc.elim (List.mem_append_left _) (fun hr => List.mem_append_right _ (List.mem_append_left _ hr))
  rcases h b p hp with left | right
  · exact .inl (left.imp (fun use a yes holds => use a (take yes) holds)
      (fun use a yes holds => use a (take yes) holds))
  · exact .inr (right.imp (fun use a yes holds => use a (take yes) holds)
      (fun use a yes holds => use a (take yes) holds))

theorem one_gate_total {q : Input} (width : narrow q.2 = true)
    (small : fits (regions (prepare q)) = true)
    (one : ∀ b ∈ (prepare q).2.2, ∀ j ∈ q.1.zipIdx, ∀ k ∈ q.1.zipIdx,
      Components.keep b j = true → Components.keep b k = true → j = k) :
    (run q).isSome = true := by
  apply run_total width small
  intro e he
  obtain ⟨b,hb,w,_,rfl⟩ := frame_entries.mp he
  obtain ⟨v,vHit,ready⟩ := Components.single_site_ready (q := (prepare q).1) (one b hb)
  have base : narrow (prepare q).1.2 = true :=
    (narrow_iff _).mpr (fun c hc => (narrow_iff _).mp width c (List.mem_filter.mp hc).1)
  have localWidth := Components.slice_width base b
  apply ready_has_verdict (q := pinInput (region (prepare q) b).1 (pins (region (prepare q) b).2 w))
    _ vHit (pin_ready ready _)
  apply (narrow_iff _).mpr
  intro c hc
  rcases List.mem_append.mp hc with old | pins
  · exact (narrow_iff _).mp localWidth c old
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pins
    exact Nat.le_succ 1

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Interface
