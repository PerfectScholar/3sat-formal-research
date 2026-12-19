import ResidualSplitPathBinaryAutarky

/-! The domain search for a binary autarky can encode 3-SAT even on all-true formulas. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.Hardness

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows mem_local)

abbrev Lit := Literal Nat
abbrev Row := Clause Nat

def flags (v : Nat) (b : Bool) : Nat := 4 + 2 * v + (if b then 1 else 0)

theorem flags_lower (v : Nat) (b : Bool) : 4 ≤ flags v b := by
  unfold flags
  omega

theorem flags_injective {u v : Nat} {a b : Bool} (h : flags u a = flags v b) : u = v ∧ a = b := by
  cases a <;> cases b <;> simp [flags] at h ⊢ <;> omega

def pads : Names := [1,2,3]

def force (v : Nat) : Row := [(0,false),(v,true)]
def choice (v : Nat) : Row := [(0,false),(flags v false,true),(flags v true,true)]
def falseFlag (l : Lit) : Lit := (flags l.1 (!l.2),true)
def padLits : Row := pads.map fun v => (v,true)
def denial (r : Row) : Row := r.dedup.map falseFlag ++ padLits.take (3 - r.dedup.length)

def skeleton (f : CNF Nat) : CNF Nat :=
  [(0,true)] :: (pads.map force ++ (f.distinctVars.map choice ++ f.map denial))

def supportRows (v : Nat) : CNF Nat :=
  if v = 0 then [] else [[(v,true)],[(v,false),(0,true)]]

def construct (f : CNF Nat) : CNF Nat :=
  skeleton f ++ (skeleton f).distinctVars.flatMap supportRows

def narrow (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)
def query (f : CNF Nat) : CNF Nat := if narrow f then construct f else construct [[]]

def ExistsRegion (f : CNF Nat) : Prop :=
  ∃ b : Names, b ≠ [] ∧ b ⊆ f.distinctVars ∧ passes f b = true

theorem region_erases_a_row {f : CNF Nat} {b : Names} (nonempty : b ≠ [])
    (live : b ⊆ f.distinctVars) : (TwoTerminal.outsideRows f b).length < f.length := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (live hv))
  apply List.length_filter_lt_length_iff_exists.mpr
  have hit : TwoTerminal.touches b r = true := (TwoTerminal.touches_iff ..).mpr ⟨(v,bit),hl,hv⟩
  exact ⟨r,hr,by simp [hit]⟩

theorem narrow_exact {f : CNF Nat} : narrow f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [narrow,List.all_eq_true]

private theorem pad_small {v : Nat} (h : v ∈ pads) : 0 < v ∧ v < 4 := by
  simp [pads] at h
  rcases h with rfl | rfl | rfl <;> decide

private theorem root_unit (f : CNF Nat) : [(0,true)] ∈ skeleton f := List.mem_cons_self

theorem construct_root_unit (f : CNF Nat) : [(0,true)] ∈ construct f :=
  List.mem_append_left _ (root_unit f)

private theorem force_row {f : CNF Nat} {v : Nat} (h : v ∈ pads) : force v ∈ skeleton f :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))

private theorem choice_row {f : CNF Nat} {v : Nat} (h : v ∈ f.distinctVars) : choice v ∈ skeleton f :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h)))

private theorem denial_row {f : CNF Nat} {r : Row} (h : r ∈ f) : denial r ∈ skeleton f :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem h)))

private theorem vars_of_row {f : CNF Nat} {r : Row} {l : Lit} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

private theorem root_live (f : CNF Nat) : 0 ∈ (skeleton f).distinctVars :=
  vars_of_row (root_unit f) List.mem_cons_self

theorem construct_names (f : CNF Nat) (v : Nat) :
    v ∈ (construct f).distinctVars ↔ v ∈ (skeleton f).distinctVars := by
  constructor
  · intro h
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp h)
    rcases List.mem_append.mp hr with original | extra
    · exact vars_of_row original hl
    · obtain ⟨u,hu,hit⟩ := List.mem_flatMap.mp extra
      have names : v = u ∨ v = 0 := by
        by_cases zero : u = 0
        · simp [supportRows,zero] at hit
        · simp [supportRows,zero] at hit
          rcases hit with rfl | rfl
          · simp at hl
            exact .inl hl.1
          · simp at hl
            exact hl.elim (fun h => .inl h.1) (fun h => .inr h.1)
      exact names.elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ root_live f)
  · intro h
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp h)
    exact vars_of_row (List.mem_append_left _ hr) hl

private theorem support_witness {f : CNF Nat} {v : Nat}
    (live : v ∈ (skeleton f).distinctVars) (ne : v ≠ 0) :
    [(v,true)] ∈ construct f ∧ [(v,false),(0,true)] ∈ construct f := by
  refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,live,?_⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,live,?_⟩)⟩ <;> simp [supportRows,ne]

private theorem local_used {f : CNF Nat} {d : Names} {r : Row} {l : Lit}
    (hr : r ∈ f) (hl : l ∈ r) (on : l.1 ∈ d) : r ∈ localRows f d :=
  mem_local.mpr ⟨hr,l,hl,on⟩

private theorem selected_units {f : CNF Nat} {d : Names} {w : Nat → Bool}
    (solves : ∀ r ∈ localRows f d, ∃ l ∈ r, l.1 ∈ d ∧ w l.1 = l.2)
    {v : Nat} (h : v ∈ d) (unit : [(v,true)] ∈ f) : w v = true := by
  obtain ⟨l,hl,_,yes⟩ := solves _ (local_used unit List.mem_cons_self h)
  rw [List.mem_singleton.mp hl] at yes
  exact yes

theorem binary_all_rows {f : CNF Nat} {d : Names} :
    BinaryBody f d ↔ ∀ r ∈ f, (trim d r).length ≤ 2 := by
  constructor
  · intro small r hr
    by_cases touched : r ∈ localRows f d
    · exact small r touched
    · have empty : trim d r = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro l hl
        exact fun h => touched (local_used hr hl (List.contains_iff_mem.mp h))
      simp [empty]
  · exact fun h _ hr => h _ (mem_local.mp hr).1

private theorem trim_denial_length {r : Row} {d : Names} (on : ∀ v ∈ pads,v ∈ d) :
    (trim d (denial r)).length =
      (r.dedup.filter fun l => d.contains (falseFlag l).1).length + (3 - r.dedup.length) := by
  have padKept : (padLits.take (3 - r.dedup.length)).filter (fun l => d.contains l.1) =
      padLits.take (3 - r.dedup.length) := by
    apply List.filter_eq_self.mpr
    intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((List.take_sublist ..).subset hl)
    exact List.contains_iff_mem.mpr (on v hv)
  simp only [trim,denial,List.filter_append,List.length_append,padKept,List.filter_map,List.length_map,
    Function.comp_def,List.length_take]
  have length : padLits.length = 3 := rfl
  rw [length,Nat.min_eq_left (Nat.sub_le ..)]

private theorem denial_width_iff {r : Row} {d : Names} (small : r.length ≤ 3)
    (on : ∀ v ∈ pads,v ∈ d) :
    (trim d (denial r)).length ≤ 2 ↔ ∃ l ∈ r, (falseFlag l).1 ∉ d := by
  have dedupSmall := (List.dedup_sublist r).length_le.trans small
  have filterSmall := List.length_filter_le (fun l => d.contains (falseFlag l).1) r.dedup
  rw [trim_denial_length on]
  have lengthEquiv : (r.dedup.filter fun l => d.contains (falseFlag l).1).length + (3-r.dedup.length) ≤ 2 ↔
      (r.dedup.filter fun l => d.contains (falseFlag l).1).length < r.dedup.length := by omega
  rw [lengthEquiv,List.length_filter_lt_length_iff_exists]
  simp

theorem construct_reads {f : CNF Nat} {d : Names} (small : ∀ r ∈ f,r.length ≤ 3)
    (nonempty : d ≠ []) (live : d ⊆ (construct f).distinctVars) (test : passes (construct f) d = true) :
    let a := fun v => d.contains (flags v true)
    0 ∈ d ∧ f.eval a = true ∧ ∀ v ∈ f.distinctVars, ∀ b, flags v b ∈ d ↔ a v = b := by
  obtain ⟨width,w,solves⟩ := passes_iff.mp test
  have signTrue {v : Nat} (h : v ∈ d) : w v = true := by
    by_cases zero : v = 0
    · subst v
      exact selected_units solves h (List.mem_append_left _ (root_unit f))
    · exact selected_units solves h
        (support_witness ((construct_names f v).mp (live h)) zero).1
  have root : 0 ∈ d := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
    by_cases zero : v = 0
    · exact zero ▸ hv
    · have row := (support_witness ((construct_names f v).mp (live hv)) zero).2
      obtain ⟨l,hl,hd,yes⟩ := solves _ (local_used row List.mem_cons_self hv)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact Bool.noConfusion ((signTrue hv).symm.trans yes)
      · exact hd
  have allPads (v : Nat) (hv : v ∈ pads) : v ∈ d := by
    have row := List.mem_append_left ((skeleton f).distinctVars.flatMap supportRows) (force_row (f := f) hv)
    obtain ⟨l,hl,hd,yes⟩ := solves _ (local_used row List.mem_cons_self root)
    simp only [force,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact Bool.noConfusion ((signTrue root).symm.trans yes)
    · exact hd
  have choices (v : Nat) (hv : v ∈ f.distinctVars) :
      (flags v false ∈ d ∨ flags v true ∈ d) ∧ ¬(flags v false ∈ d ∧ flags v true ∈ d) := by
    have row := List.mem_append_left ((skeleton f).distinctVars.flatMap supportRows) (choice_row hv)
    have localRow := local_used row List.mem_cons_self root
    constructor
    · obtain ⟨l,hl,hd,yes⟩ := solves _ localRow
      simp only [choice,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Bool.noConfusion ((signTrue root).symm.trans yes)
      · exact .inl hd
      · exact .inr hd
    · rintro ⟨first,second⟩
      have cap := width _ localRow
      have cover : trim d (choice v) = choice v := by
        simp [trim,choice,root,first,second]
      rw [cover] at cap
      exact (by decide : ¬ 3 ≤ 2) cap
  let a (v : Nat) := d.contains (flags v true)
  have chosen (v : Nat) (hv : v ∈ f.distinctVars) (b : Bool) : flags v b ∈ d ↔ a v = b := by
    cases b
    · have law := choices v hv
      change flags v false ∈ d ↔ d.contains (flags v true) = false
      rw [Bool.eq_false_iff,ne_eq]
      exact ⟨fun h notH => law.2 ⟨h,List.contains_iff_mem.mp notH⟩,
        fun h => law.1.resolve_right (fun t => h (List.contains_iff_mem.mpr t))⟩
    · exact List.contains_iff_mem.symm
  refine ⟨root,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_,chosen⟩
  have cap := binary_all_rows.mp width _ (List.mem_append_left _ (denial_row hr))
  obtain ⟨l,hl,notChosen⟩ := (denial_width_iff (small r hr) allPads).mp cap
  have off := fun h => notChosen ((chosen l.1 (vars_of_row hr hl) (!l.2)).mpr h)
  have yes : a l.1 = l.2 := by cases h : a l.1 <;> cases b : l.2 <;> simp_all
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,yes⟩

theorem construct_implies_sat {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3)
    (existsRegion : ExistsRegion (construct f)) : f.Satisfiable := by
  obtain ⟨d,nonempty,live,test⟩ := existsRegion
  exact ⟨_,(construct_reads small nonempty live test).2.1⟩

private theorem row_cases {f : CNF Nat} {r : Row} (hr : r ∈ construct f) :
    (∃ v, r = [(v,true)]) ∨ (∃ v ∈ pads, r = force v) ∨
    (∃ v ∈ f.distinctVars, r = choice v) ∨ (∃ s ∈ f, r = denial s) ∨
    (∃ v ≠ 0,r = [(v,false),(0,true)]) := by
  rcases List.mem_append.mp hr with bare | extra
  · rcases List.mem_cons.mp bare with rfl | block
    · exact .inl ⟨0,rfl⟩
    · rcases List.mem_append.mp block with pad | rest
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp pad
        exact .inr (.inl ⟨v,hv,rfl⟩)
      · rcases List.mem_append.mp rest with opt | ban
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp opt
          exact .inr (.inr (.inl ⟨v,hv,rfl⟩))
        · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ban
          exact .inr (.inr (.inr (.inl ⟨s,hs,rfl⟩)))
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp extra
    by_cases zero : v = 0
    · simp [supportRows,zero] at h
    · simp [supportRows,zero] at h
      rcases h with rfl | rfl
      · exact .inl ⟨v,rfl⟩
      · exact .inr (.inr (.inr (.inr ⟨v,zero,rfl⟩)))

private theorem denial_positive {r : Row} {l : Lit} (h : l ∈ denial r) : l.2 = true := by
  rcases List.mem_append.mp h with left | right
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp left
    rfl
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp ((List.take_sublist ..).subset right)
    rfl

private theorem denial_length (r : Row) :
    (denial r).length = r.dedup.length + (3 - r.dedup.length) := by
  simp only [denial,List.length_append,List.length_map,List.length_take]
  have size : padLits.length = 3 := rfl
  rw [size,Nat.min_eq_left (Nat.sub_le ..)]

def domain (f : CNF Nat) (a : Nat → Bool) : Names :=
  0 :: (pads ++ f.distinctVars.map fun v => flags v (a v))

theorem construct_certificate {f : CNF Nat} {a : Nat → Bool}
    (small : ∀ r ∈ f,r.length ≤ 3) (solves : f.eval a = true) :
    let d := domain f a
    0 ∈ d ∧ d ⊆ (construct f).distinctVars ∧ passes (construct f) d = true ∧
      ∀ v b, flags v b ∈ d ↔ v ∈ f.distinctVars ∧ a v = b := by
  let d := domain f a
  have root : 0 ∈ d := List.mem_cons_self
  have padding (v : Nat) (h : v ∈ pads) : v ∈ d :=
    List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have pick (v : Nat) (h : v ∈ f.distinctVars) : flags v (a v) ∈ d :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h))
  have read (v : Nat) (b : Bool) : flags v b ∈ d ↔ v ∈ f.distinctVars ∧ a v = b := by
    constructor
    · intro h
      have top := flags_lower v b
      rcases List.mem_cons.mp h with zero | rest
      · omega
      rcases List.mem_append.mp rest with first | second
      · have bound := (pad_small first).2
        omega
      · obtain ⟨u,hu,same⟩ := List.mem_map.mp second
        obtain ⟨rfl,sign⟩ := flags_injective same
        exact ⟨hu,sign⟩
    · rintro ⟨hv,rfl⟩
      exact pick v hv
  have active : d ⊆ (construct f).distinctVars := by
    intro v hv
    apply (construct_names f v).mpr
    rcases List.mem_cons.mp hv with rfl | tail
    · exact root_live f
    rcases List.mem_append.mp tail with atPad | option
    · exact vars_of_row (force_row atPad) (List.mem_cons_of_mem _ List.mem_cons_self)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp option
      cases a u <;> apply vars_of_row (choice_row hu) (l := (flags u _,true)) <;> simp [choice]
  refine ⟨root,active,passes_iff.mpr ⟨binary_all_rows.mpr ?_,⟨fun _ => true,?_⟩⟩,read⟩
  · intro r hr
    rcases row_cases hr with ⟨v,rfl⟩ | ⟨v,_,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨s,hs,rfl⟩ | ⟨v,_,rfl⟩
    · exact List.length_filter_le .. |>.trans (by simp)
    · exact List.length_filter_le .. |>.trans (by simp [force])
    · have flagMem (b : Bool) : flags v b ∈ d ↔ a v = b :=
        (read v b).trans (and_iff_right hv)
      change (trim d (choice v)).length ≤ 2
      cases bit : a v <;> simp [trim,choice,root,flagMem,bit]
    · obtain ⟨l,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp solves s hs)
      refine (denial_width_iff (small s hs) padding).mpr ⟨l,used,fun chosen => ?_⟩
      have eq := ((read l.1 (!l.2)).mp chosen).2
      cases h : l.2 <;> simp_all
    · exact List.length_filter_le .. |>.trans (by simp)
  · intro r hr
    obtain ⟨inF,l,hl,touched⟩ := mem_local.mp hr
    rcases row_cases inF with ⟨v,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨s,_,rfl⟩ | ⟨v,_,rfl⟩
    · exact ⟨l,hl,touched,by rw [List.mem_singleton.mp hl]⟩
    · exact ⟨(v,true),List.mem_cons_of_mem _ List.mem_cons_self,padding v hv,rfl⟩
    · refine ⟨(flags v (a v),true),?_,pick v hv,rfl⟩
      cases a v <;> simp [choice]
    · exact ⟨l,hl,touched,(denial_positive hl).symm⟩
    · exact ⟨(0,true),List.mem_cons_of_mem _ List.mem_cons_self,root,rfl⟩

theorem sat_implies_construct {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3)
    (sat : f.Satisfiable) : ExistsRegion (construct f) := by
  obtain ⟨a,solves⟩ := sat
  obtain ⟨root,live,passes,_⟩ := construct_certificate small solves
  exact ⟨domain f a,fun empty => List.not_mem_nil (empty ▸ root),live,passes⟩

theorem construct_exact {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) :
    ExistsRegion (construct f) ↔ f.Satisfiable :=
  ⟨construct_implies_sat small,sat_implies_construct small⟩

theorem query_exact (f : CNF Nat) : ExistsRegion (query f) ↔ f ∈ ThreeSAT := by
  change ExistsRegion (query f) ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  by_cases small : narrow f = true
  · have h := narrow_exact.mp small
    rw [query,ite_eq_left small,construct_exact h]
    exact ⟨fun model => ⟨h,model⟩,And.right⟩
  · have h : ¬ ∀ r ∈ f,r.length ≤ 3 := fun valid => small (narrow_exact.mpr valid)
    have bad : ¬ ExistsRegion (construct [[]]) := fun region => by
      obtain ⟨a,sat⟩ := construct_implies_sat (by simp) region
      simp at sat
    simp [query,small,h,bad]

theorem construct_all_true (f : CNF Nat) : (construct f).eval (fun _ => true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases row_cases hr with ⟨v,rfl⟩ | ⟨v,_,rfl⟩ | ⟨v,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨v,_,rfl⟩
  · exact ⟨(v,true),List.mem_cons_self,rfl⟩
  · exact ⟨(v,true),List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
  · exact ⟨(flags v false,true),List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
  · have alive : denial s ≠ [] := by
      intro empty
      have h := denial_length s
      rw [empty,List.length_nil] at h
      omega
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ alive
    exact ⟨l,hl,(denial_positive hl).symm⟩
  · exact ⟨(0,true),List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩

theorem construct_width {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ construct f,r.length ≤ 3 := by
  intro r hr
  rcases row_cases hr with ⟨v,rfl⟩ | ⟨v,_,rfl⟩ | ⟨v,_,rfl⟩ | ⟨s,hs,rfl⟩ | ⟨v,_,rfl⟩
  · simp
  · simp [force]
  · simp [choice]
  · have sub := (List.dedup_sublist s).length_le.trans (small s hs)
    rw [denial_length]
    omega
  · simp

theorem construct_dual_horn (f : CNF Nat) :
    ∀ r ∈ construct f, (r.filter fun l => !l.2).length ≤ 1 := by
  intro r hr
  rcases row_cases hr with ⟨v,rfl⟩ | ⟨v,_,rfl⟩ | ⟨v,_,rfl⟩ | ⟨s,hs,rfl⟩ | ⟨v,_,rfl⟩
  · simp
  · simp [force]
  · simp [choice]
  · have empty : (denial s).filter (fun l => !l.2) = [] := by
      exact List.filter_eq_nil_iff.mpr fun l hl => by simp [denial_positive hl]
    simp [empty]
  · simp

theorem construct_distinct_names (f : CNF Nat) :
    ∀ r ∈ construct f, (r.map Prod.fst).Nodup := by
  intro r hr
  rcases row_cases hr with ⟨v,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨v,ne,rfl⟩
  · simp
  · have away : 0 ≠ v := Nat.ne_of_lt (pad_small hv).1
    simp [force,away]
  · have left : 0 ≠ flags v false := by have h := flags_lower v false; omega
    have right : 0 ≠ flags v true := by have h := flags_lower v true; omega
    have distinct : flags v false ≠ flags v true := fun h => Bool.false_ne_true (flags_injective h).2
    simp [choice,left,right,distinct]
  · let name (l : Lit) := (falseFlag l).1
    have inj : Function.Injective name := by
      rintro ⟨u,a⟩ ⟨v,b⟩ eq
      obtain ⟨same,sign⟩ := flags_injective eq
      exact Prod.ext same (by cases a <;> cases b <;> simp_all)
    have padsMap : (padLits.take (3-s.dedup.length)).map Prod.fst = pads.take (3-s.dedup.length) := by
      simp [padLits,List.map_take,List.map_map,Function.comp_def]
    rw [denial,List.map_append,List.map_map,padsMap,List.nodup_append]
    change (s.dedup.map name).Nodup ∧ (pads.take (3-s.dedup.length)).Nodup ∧ _
    refine ⟨(List.nodup_dedup _).map inj,(show pads.Nodup by decide).sublist (List.take_sublist ..),?_⟩
    intro a ha b hb equal
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp ha
    have hi := flags_lower l.1 (!l.2)
    have lo := (pad_small ((List.take_sublist ..).subset hb)).2
    change flags l.1 (!l.2) = b at equal
    omega
  · simp [ne]

def Promise (f : CNF Nat) : Prop :=
  (∀ r ∈ f,r.length ≤ 3) ∧ (∀ r ∈ f,(r.map Prod.fst).Nodup) ∧
    (∀ r ∈ f,(r.filter fun l => !l.2).length ≤ 1) ∧ f.eval (fun _ => true) = true

theorem query_promise (f : CNF Nat) : Promise (query f) := by
  by_cases h : narrow f = true
  · simpa [query,h] using (show Promise (construct f) from
      ⟨construct_width (narrow_exact.mp h),construct_distinct_names _,construct_dual_horn _,construct_all_true _⟩)
  · simpa [query,h] using (show Promise (construct [[]]) from
      ⟨construct_width (by simp),construct_distinct_names _,construct_dual_horn _,construct_all_true _⟩)

theorem query_distinct_names (f : CNF Nat) :
    ∀ r ∈ query f, (r.map Prod.fst).Nodup := (query_promise f).2.1

def Language : Set (CNF Nat) := {f | Promise f ∧ ExistsRegion f}

theorem empty_inputs_separate : ExistsRegion (query []) ∧ ¬ ExistsRegion (query [[]]) := by
  exact ⟨(query_exact []).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩,
    fun yes => by obtain ⟨_,a,h⟩ := (query_exact [[]]).mp yes; simp at h⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.Hardness
