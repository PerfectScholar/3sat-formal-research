import ResidualScopeGuardStarTriangleFreeSharedBound

/-! Recognize the shared attachments directly from their encoded names. Rows
can be interleaved or duplicated. No source formula or colour map is needed. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

open Cslib.Logic.PL
open Padding (Gadget freshName pad)
open LinearEncoding (original)

def tagged (l : Literal Nat) : Bool := l.1 % 4 == 3

def attachment (r : Clause Nat) : Bool := r.all tagged

def body (f : CNF Nat) : CNF Nat := f.filter (fun r => !attachment r)

def attachments (f : CNF Nat) : CNF Nat := f.filter attachment

def colourOf (g : Gadget) (l : Literal Nat) : Nat := l.1 / 4 / g.bound

def isPort (g : Gadget) (l : Literal Nat) : Bool := (l.1 / 4) % g.bound == g.port.1

def allowed (g : Gadget) (l : Literal Nat) : Bool := !tagged l || isPort g l

def colours (g : Gadget) (f : CNF Nat) : List Nat :=
  ((f.flatten.filter tagged).map (colourOf g)).dedup

def expected (g : Gadget) (f : CNF Nat) : CNF Nat := (colours g f).flatMap (pad g)

def covers (a b : CNF Nat) : Bool := a.all b.contains

def check (g : Gadget) (f : CNF Nat) : Bool :=
  let main := body f
  let actual := attachments f
  let needed := expected g main
  main.all (fun r => r.all (allowed g)) && covers needed actual && covers actual needed

def rewriteRow (g : Gadget) (r : Clause Nat) : Option (Clause Nat) :=
  if r.any (fun l => tagged l && l.2 != g.port.2) then none else
    some (r.filter (fun l => !tagged l))

def strip (g : Gadget) (f : CNF Nat) : CNF Nat := f.filterMap (rewriteRow g)

def extract (g : Gadget) (f : CNF Nat) : Option (CNF Nat) :=
  if check g f then some (strip g (body f)) else none

private theorem covers_exact {a b : CNF Nat} : covers a b = true ↔ a ⊆ b := by
  simp only [covers,List.all_eq_true,List.contains_iff_mem,List.subset_def]

theorem check_exact {g : Gadget} {f : CNF Nat} : check g f = true ↔
    (∀ r ∈ body f,∀ l ∈ r,allowed g l = true) ∧
      expected g (body f) ⊆ attachments f ∧ attachments f ⊆ expected g (body f) := by
  simp only [check,Bool.and_eq_true,covers_exact,List.all_eq_true,and_assoc]

theorem tagged_address {g : Gadget} {l : Literal Nat} (tag : tagged l = true)
    (port : isPort g l = true) : l.1 = freshName g (colourOf g l) g.port.1 := by
  have last : l.1 % 4 = 3 := beq_iff_eq.mp tag
  have inner : (l.1/4) % g.bound = g.port.1 := beq_iff_eq.mp port
  have one := Nat.mod_add_div l.1 4
  have two := Nat.mod_add_div (l.1/4) g.bound
  unfold freshName colourOf
  omega

private theorem colour_present {g : Gadget} {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ f) (hl : l ∈ r) (tag : tagged l = true) : colourOf g l ∈ colours g f :=
  List.mem_dedup.mpr (List.mem_map.mpr ⟨l,List.mem_filter.mpr
    ⟨List.mem_flatten.mpr ⟨r,hr,hl⟩,tag⟩,rfl⟩)

private theorem opposite_bit : ∀ (x y : Bool),(x == y) = false → x = !y := by decide +kernel

private theorem flipped_phase : ∀ (lit port : Bool),(lit != port) = true ↔ (!port) = lit := by decide +kernel

theorem model_forces_port {g : Gadget} {f : CNF Nat} {a : Nat → Bool} (ready : check g f = true)
    (model : f.eval a = true) {r : Clause Nat} (hr : r ∈ body f) {l : Literal Nat} (hl : l ∈ r)
    (tag : tagged l = true) : a l.1 = !g.port.2 := by
  obtain ⟨ok,havePads,_⟩ := check_exact.mp ready
  have port : isPort g l = true := by simpa [allowed,tag] using ok r hr l hl
  have block : (pad g (colourOf g l)).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    have inExpected := List.mem_flatMap.mpr ⟨colourOf g l,colour_present hr hl tag,hq⟩
    exact (CNF.eval_eq_true_iff ..).mp model q (List.mem_filter.mp (havePads inExpected)).1
  rw [pad,CNF.eval_relabel] at block
  have off := g.forced _ block
  have addr := tagged_address tag port
  rw [addr]
  change (a (freshName g (colourOf g l) g.port.1) == g.port.2) = false at off
  exact opposite_bit _ _ off

private theorem rewriteRow_exact (g : Gadget) (r : Clause Nat) (a : Nat → Bool)
    (forced : ∀ l ∈ r,tagged l = true → a l.1 = !g.port.2) :
    ((rewriteRow g r).map (Clause.eval a)).getD true = r.eval a := by
  unfold rewriteRow
  split
  · rename_i hit
    obtain ⟨l,hl,flag⟩ := List.any_eq_true.mp hit
    obtain ⟨tag,phase⟩ := Bool.and_eq_true_iff.mp flag
    have value := forced l hl tag
    have satisfied : a l.1 = l.2 := value.trans ((flipped_phase _ _).mp phase)
    exact ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,satisfied⟩).symm
  · rename_i miss
    apply Bool.eq_iff_iff.mpr
    simp only [Option.map_some,Option.getD_some,Clause.eval_eq_true_iff,List.mem_filter]
    constructor
    · rintro ⟨l,⟨hl,_⟩,value⟩
      exact ⟨l,hl,value⟩
    · rintro ⟨l,hl,value⟩
      refine ⟨l,⟨hl,?_⟩,value⟩
      cases tag : tagged l
      · rfl
      · exfalso
        apply miss
        refine List.any_eq_true.mpr ⟨l,hl,?_⟩
        have val := forced l hl tag
        exact Bool.and_eq_true_iff.mpr ⟨tag,(flipped_phase _ _).mpr (val.symm.trans value)⟩

private theorem strip_exact (g : Gadget) (f : CNF Nat) (a : Nat → Bool)
    (forced : ∀ r ∈ f,∀ l ∈ r,tagged l = true → a l.1 = !g.port.2) :
    (strip g f).eval a = f.eval a := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun q h => forced q (List.mem_cons_of_mem _ h))
    have head := rewriteRow_exact g r a (forced r List.mem_cons_self)
    cases step : rewriteRow g r with
    | none => simpa [strip,List.filterMap_cons,step,CNF.eval_cons,← head] using tail
    | some q =>
      simp only [strip,List.filterMap_cons,step,Option.map_some,Option.getD_some,CNF.eval_cons] at head ⊢
      rw [head]
      exact congrArg (fun b => r.eval a && b) tail

private theorem strip_no_tag {g : Gadget} {f : CNF Nat} {v : Nat} (hv : v ∈ (strip g f).vars) :
    v % 4 ≠ 3 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨q,_,seen⟩ := List.mem_filterMap.mp hr
  unfold rewriteRow at seen
  split at seen
  · simp at seen
  · have back := Option.some.inj seen
    rw [← back] at hl
    have no := (List.mem_filter.mp hl).2
    simpa [tagged] using no

private def extend (g : Gadget) (fill a : Nat → Bool) (v : Nat) : Bool :=
  if v % 4 = 3 then fill ((v/4)%g.bound) else a v

private theorem extend_pad (g : Gadget) (fill a : Nat → Bool) (ok : g.formula.eval fill = true)
    (c : Nat) : (pad g c).eval (extend g fill a) = true := by
  rw [pad,CNF.eval_relabel]
  exact (CNF.eval_congr fun v hv => by
    simp [extend,Padding.newName_tag,(Padding.freshName_decode g c (g.range v hv)).2]).trans ok

private theorem extend_body {g : Gadget} {f : CNF Nat} (ready : check g f = true)
    {a : Nat → Bool} (sat : (strip g (body f)).eval a = true) :
    ∃ b, f.eval b = true ∧ ∀ v : Nat,v % 4 ≠ 3 → b v = a v := by
  obtain ⟨valid,_,actual⟩ := check_exact.mp ready
  obtain ⟨fill,model⟩ := g.live
  let b := extend g fill a
  have off : fill g.port.1 = !g.port.2 := by
    have h := g.forced fill model
    change (fill g.port.1 == g.port.2) = false at h
    exact opposite_bit _ _ h
  have kept (v : Nat) (notTag : v % 4 ≠ 3) : b v = a v := by simp [b,extend,notTag]
  have force (r : Clause Nat) (hr : r ∈ body f) (l : Literal Nat) (hl : l ∈ r) (tag : tagged l = true) :
      b l.1 = !g.port.2 := by
    have port : isPort g l = true := by simpa [allowed,tag] using valid r hr l hl
    have eq : (l.1/4)%g.bound = g.port.1 := beq_iff_eq.mp port
    have residue : l.1%4 = 3 := beq_iff_eq.mp tag
    simp [b,extend,residue,eq,off]
  have mainSat : (body f).eval b = true := by
    rw [← strip_exact g (body f) b force]
    have agree := CNF.eval_congr (φ := strip g (body f)) (σ := b) (τ := a)
      (fun v hv => kept v (strip_no_tag hv))
    exact agree.trans sat
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,kept⟩
  intro r hr
  cases h : attachment r
  · exact (CNF.eval_eq_true_iff ..).mp mainSat r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
  · have used := actual (List.mem_filter.mpr ⟨hr,h⟩)
    obtain ⟨c,_,inPad⟩ := List.mem_flatMap.mp used
    exact (CNF.eval_eq_true_iff ..).mp (extend_pad g fill a model c) r inPad

theorem extract_projects {g : Gadget} {f out : CNF Nat} (hit : extract g f = some out)
    (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b, f.eval b = true ∧ ∀ v : Nat,v % 4 ≠ 3 → b v = a v := by
  cases ready : check g f with
  | false => simp [extract,ready] at hit
  | true =>
    have same := Option.some.inj (by simpa only [extract,ready,ite_true] using hit :
      some (strip g (body f)) = some out)
    subst out
    refine ⟨extend_body ready,?_⟩
    rintro ⟨b,model,agree⟩
    rw [← CNF.eval_congr (φ := strip g (body f)) (σ := b) (τ := a)
      (fun v hv => agree v (strip_no_tag hv)),strip_exact g _ b (fun _ hr _ hl tag => model_forces_port ready model hr hl tag)]
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1

theorem extract_exact {g : Gadget} {f out : CNF Nat} (hit : extract g f = some out) :
    out.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,sat⟩
    obtain ⟨b,formula,_⟩ := (extract_projects hit a).mp sat
    exact ⟨b,formula⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(extract_projects hit b).mpr ⟨b,model,fun _ _ => rfl⟩⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

