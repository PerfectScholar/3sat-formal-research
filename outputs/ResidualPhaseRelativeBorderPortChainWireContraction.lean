import ResidualPhaseRelativeBorderPortChainLocalWires
import ResidualHornPairNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open ParityReach (Edge)

abbrev Inputs := Nat × Nat
abbrev GateView := Nat × Inputs

def view (c : Constraint Table Nat) : Option GateView :=
  if c.rel.arity==3 && c.rel.rows==LocalWires.orRows && c.scope.length==3 then
    some (c.scope.getD 0 0,c.scope.getD 1 0,c.scope.getD 2 0)
  else none

def mentions (p : Inputs) (c : Constraint Table Nat) : Bool :=
  c.scope.contains p.1 || c.scope.contains p.2

def recognizes (p : Inputs) (c : Constraint Table Nat) : Bool :=
  match view c with
  | none => false
  | some v => v.2==p && v.1!=p.1 && v.1!=p.2

def peer (p : Inputs) (c : Constraint Table Nat) : Bool :=
  if mentions p c then recognizes p c else true

def privatePair (f : Tables) (p : Inputs) : Bool :=
  p.1!=p.2 && f.all (peer p)

def peel (f : Tables) (c : Constraint Table Nat) : Option GateView :=
  match view c with
  | none => none
  | some v => if privatePair f v.2 then some v else none

def peeled (f : Tables) : List GateView := f.filterMap (peel f)

def residue (f : Tables) : Tables := f.filter (fun c => (peel f c).isNone)

def link (vs : List GateView) (v : GateView) : List Edge :=
  (vs.filter (fun w => w.2==v.2)).map fun w => (v.1,w.1,false)

def edges (f : Tables) : List Edge :=
  let gates := peeled f
  gates.flatMap (link gates)

def selected (f : Tables) (v : Nat) : Option GateView :=
  (peeled f).find? (fun g => v==g.2.1 || v==g.2.2)

def restore (f : Tables) (a : Nat → Bool) (v : Nat) : Bool :=
  match selected f v with
  | none => a v
  | some g => if v=g.2.1 then a g.1 else false

theorem view_eq {c : Constraint Table Nat} {v : GateView} :
    view c=some v ↔ c=LocalWires.orTable v.1 v.2.1 v.2.2 := by
  constructor
  · intro h
    unfold view at h
    split at h
    · rename_i good
      have ⟨⟨arity,rows⟩,size⟩ : (c.rel.arity=3 ∧ c.rel.rows=LocalWires.orRows) ∧ c.scope.length=3 := by
        simpa only [Bool.and_eq_true,beq_iff_eq] using good
      obtain ⟨⟨n,rs⟩,ns⟩ := c
      change n=3 at arity
      change rs=LocalWires.orRows at rows
      change ns.length=3 at size
      subst n
      subst rs
      rcases ns with _ | ⟨o,_ | ⟨l,_ | ⟨r,tail⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at size
      · omega
      · omega
      · omega
      have nil : tail=[] := List.length_eq_zero_iff.mp (by omega)
      subst tail
      obtain rfl := Option.some.inj h
      rfl
    · contradiction
  · rintro rfl
    rfl

theorem peel_eq {f : Tables} {c : Constraint Table Nat} {v : GateView} :
    peel f c=some v ↔ view c=some v ∧ privatePair f v.2=true := by
  unfold peel
  cases h : view c with
  | none => simp
  | some w =>
    cases hit : privatePair f w.2
    · simp [hit]
      rintro rfl
      exact hit
    · simp [hit]
      exact fun eq => eq ▸ hit

theorem peeled_spec {f : Tables} {v : GateView} :
    v∈peeled f ↔ LocalWires.orTable v.1 v.2.1 v.2.2∈f ∧ privatePair f v.2=true := by
  simp only [peeled,List.mem_filterMap,peel_eq,view_eq]
  constructor
  · rintro ⟨c,hc,rfl,h⟩
    exact ⟨hc,h⟩
  · rintro ⟨hc,h⟩
    exact ⟨_,hc,rfl,h⟩

theorem link_spec {f : Tables} {v w : GateView} (hv : v∈peeled f) (hw : w∈peeled f) (same : w.2=v.2) :
    (v.1,w.1,false)∈edges f :=
  List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (List.mem_filter.mpr ⟨hw,beq_iff_eq.mpr same⟩)⟩

theorem edges_spec {f : Tables} {e : Edge} (he : e∈edges f) :
    ∃ v∈peeled f, ∃ w∈peeled f, w.2=v.2 ∧ e=(v.1,w.1,false) := by
  obtain ⟨v,hv,found⟩ := List.mem_flatMap.mp he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp found
  obtain ⟨member,key⟩ := List.mem_filter.mp hw
  exact ⟨v,hv,w,member,beq_iff_eq.mp key,rfl⟩

theorem source_edges {f : Tables} {a : Nat → Bool} (satisfies : f.eval Table.sem a=true)
    {e : Edge} (he : e∈edges f) : a e.1=a e.2.1 := by
  obtain ⟨v,hv,w,hw,same,rfl⟩ := edges_spec he
  have evalV := (LocalWires.or_eval ..).mp (List.all_eq_true.mp satisfies _ (peeled_spec.mp hv).1)
  have evalW := (LocalWires.or_eval ..).mp (List.all_eq_true.mp satisfies _ (peeled_spec.mp hw).1)
  exact evalV.trans (by simpa only [same] using evalW.symm)

private theorem mentions_iff {p : Inputs} {c : Constraint Table Nat} :
    mentions p c=true ↔ p.1∈c.scope ∨ p.2∈c.scope := by
  simp only [mentions,Bool.or_eq_true,List.contains_iff_mem]

private theorem peer_of_mention {f : Tables} {p : Inputs} (private_ : privatePair f p=true)
    {c : Constraint Table Nat} (used : c∈f) (touches : mentions p c=true) :
    ∃ v : GateView, view c=some v ∧ v.2=p ∧ v.1≠p.1 ∧ v.1≠p.2 := by
  have all : f.all (peer p)=true := by
    have parts : (p.1!=p.2)=true ∧ f.all (peer p)=true := by
      simpa only [privatePair,Bool.and_eq_true] using private_
    exact parts.2
  have ok := List.all_eq_true.mp all c used
  have fits : recognizes p c=true := by simpa only [peer,touches,ite_true] using ok
  cases found : view c with
  | none => simp [recognizes,found] at fits
  | some v =>
    exact ⟨v,rfl,by simpa [recognizes,found,and_assoc] using fits⟩

private theorem selected_some {f : Tables} {v : Nat} {g : GateView} (h : selected f v=some g) :
    g∈peeled f ∧ (v=g.2.1 ∨ v=g.2.2) :=
  ⟨List.mem_of_find?_eq_some h,by simpa only [Bool.or_eq_true,beq_iff_eq] using List.find?_some h⟩

private theorem selection_exists {f : Tables} {g : GateView} (hg : g∈peeled f) {v : Nat}
    (atInput : v=g.2.1 ∨ v=g.2.2) : ∃ p : GateView, selected f v=some p := by
  cases h : selected f v with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have hit : (v==g.2.1 || v==g.2.2)=true := by simpa only [Bool.or_eq_true,beq_iff_eq] using atInput
    exact False.elim ((List.find?_eq_none.mp h g hg) hit)

private theorem selected_same {f : Tables} {g p : GateView} (hg : g∈peeled f) {v : Nat}
    (atInput : v=g.2.1 ∨ v=g.2.2) (choice : selected f v=some p) : p.2=g.2 := by
  have ⟨hp,hv⟩ := selected_some choice
  have present := (peeled_spec.mp hp).1
  have visible : mentions g.2 (LocalWires.orTable p.1 p.2.1 p.2.2)=true := by
    apply mentions_iff.mpr
    have input : v∈(LocalWires.orTable p.1 p.2.1 p.2.2).scope := by
      rcases hv with rfl | rfl <;> simp [LocalWires.orTable]
    rcases atInput with rfl | rfl
    · exact Or.inl input
    · exact Or.inr input
  obtain ⟨q,hq,same,_,_⟩ := peer_of_mention (peeled_spec.mp hg).2 present visible
  have eq : q=p := Option.some.inj (hq.symm.trans (view_eq.mpr rfl))
  exact eq ▸ same

private theorem nonprivate_output {f : Tables} {g : GateView} (hg : g∈peeled f) :
    selected f g.1=none := by
  cases atOutput : selected f g.1 with
  | none => rfl
  | some p =>
    obtain ⟨hp,h⟩ := selected_some atOutput
    have visible : mentions p.2 (LocalWires.orTable g.1 g.2.1 g.2.2)=true := by
      apply mentions_iff.mpr
      have here : g.1∈(LocalWires.orTable g.1 g.2.1 g.2.2).scope := List.mem_cons_self
      rcases h with eq | eq
      · exact Or.inl (eq ▸ here)
      · exact Or.inr (eq ▸ here)
    obtain ⟨q,hq,_,nl,nr⟩ := peer_of_mention (peeled_spec.mp hp).2 (peeled_spec.mp hg).1 visible
    have eq : q=g := Option.some.inj (hq.symm.trans (view_eq.mpr rfl))
    subst q
    rcases h with hl | hr
    · exact False.elim (nl hl)
    · exact False.elim (nr hr)

private theorem keeps_nonprivate {f : Tables} {c : Constraint Table Nat} (keep : c∈residue f)
    {v : Nat} (used : v∈c.scope) : selected f v=none := by
  cases found : selected f v with
  | none => rfl
  | some p =>
    have ⟨hp,hv⟩ := selected_some found
    have ⟨inF,notPeeled⟩ := List.mem_filter.mp keep
    have hit : mentions p.2 c=true := by
      apply mentions_iff.mpr
      rcases hv with eq | eq
      · exact Or.inl (eq ▸ used)
      · exact Or.inr (eq ▸ used)
    obtain ⟨w,seen,match_,_,_⟩ := peer_of_mention (peeled_spec.mp hp).2 inF hit
    have removable : peel f c=some w := peel_eq.mpr ⟨seen,by rw [match_]; exact (peeled_spec.mp hp).2⟩
    simp [removable] at notPeeled

theorem restore_model {f : Tables} {a : Nat → Bool} (satisfies : (residue f).eval Table.sem a=true)
    (equal : ∀ e∈edges f, a e.1=a e.2.1) : f.eval Table.sem (restore f a)=true := by
  apply List.all_eq_true.mpr
  intro c hc
  cases h : peel f c with
  | none =>
    have kept : c∈residue f := List.mem_filter.mpr ⟨hc,by simp [h]⟩
    refine (Constraint.eval_congr (sem := Table.sem) (fun v used => ?_)).trans
      (List.all_eq_true.mp satisfies c kept)
    simp only [restore,keeps_nonprivate kept used]
  | some g =>
    have hg : g∈peeled f := List.mem_filterMap.mpr ⟨c,hc,h⟩
    have props : g.2.1≠g.2.2 ∧ f.all (peer g.2)=true := by
      simpa only [privatePair,Bool.and_eq_true,bne_iff_ne] using (peeled_spec.mp hg).2
    have distinct := props.1
    have inputLow : restore f a g.2.1=a g.1 := by
      obtain ⟨p,selectedP⟩ := selection_exists hg (Or.inl rfl)
      have same := selected_same hg (Or.inl rfl) selectedP
      have reflect := equal _ (link_spec (selected_some selectedP).1 hg same.symm)
      simpa [restore,selectedP,same] using reflect
    have inputHigh : restore f a g.2.2=false := by
      obtain ⟨p,selectedP⟩ := selection_exists hg (Or.inr rfl)
      have same := selected_same hg (Or.inr rfl) selectedP
      simp [restore,selectedP,same,Ne.symm distinct]
    rw [view_eq.mp (peel_eq.mp h).1,LocalWires.or_eval,inputLow,inputHigh]
    simp [restore,nonprivate_output hg]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction
