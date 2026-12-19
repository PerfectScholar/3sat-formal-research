import ResidualBinarySaturationBufferedRoles
import ResidualChainMatchingLayoutView
import ResidualBinarySaturationSharedAssembly

namespace CanonicalResidual.LocalBinary.RelationalPorts

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (Indexed original)
open Encoding (Site core copy guard key link sites site_mem reads)
open Encoding.DetachImage (Presented port_is_learned)
open Encoding.SharedPads (assemble sharedLink sharedPort baseLink)
open Padding (Gadget buffered pad freshName)
open SemanticSupport.ForcedFlood.Detach (learned)
open ChainMatching.Layout (Arranged sameLits sameLits_exact)
open BoundedInputResolution (opposite)

set_option maxHeartbeats 1950000
set_option maxRecDepth 19000

/-- Separates recognition from the implication checks that justify projection. -/
structure Roles (g : Gadget) (f raw : CNF Nat) (name : Nat → Nat) (roles : List Nat) : Prop where
  original_off (v : Nat) : atOriginal name v ∉ roles
  copy_off (s : Site) : s ∈ sites f → atCopy name s ∉ roles
  port_on (s : Site) : s ∈ sites f → name (guard g s).1 ∈ roles
  pad_on {s : Site} (hs : s ∈ sites f) {r q : Clause Nat}
    (inside : r ∈ pad g (key s)) (perm : q.Perm (r.relabel name)) :
    ∃ l ∈ q, l.1 ∈ roles
  owns_negative {s : Site} (hs : s ∈ sites f) {q : Clause Nat} (hq : q ∈ raw)
    (hit : (atCopy name s,false) ∈ q) : q.Perm ((link g s).relabel name)


/-- Role evidence for an assembly with shared ports, independent of how the
    recognition pass found those roles. -/
structure AssemblyRoles (g : Gadget) (paint : Site → Nat) (f raw : CNF Nat) (cs : List Nat)
    (name : Nat → Nat) (roles : List Nat) (k : Nat) : Prop where
  original_off (v : Nat) : atOriginal name v ∉ roles
  copy_off (s : Site) : s ∈ sites f → atCopy name s ∉ roles
  port_on (s : Site) : s ∈ sites f → name (sharedPort g (paint s)).1 ∈ roles
  unit (s : Site) : s ∈ sites f → [opposite (moved name (sharedPort g (paint s)))] ∈ learned k raw
  pad_on {c : Nat} (hc : c ∈ cs) {r q : Clause Nat}
    (inside : r ∈ pad g c) (perm : q.Perm (r.relabel name)) :
    ∃ l ∈ q, l.1 ∈ roles
  owns_negative {s : Site} (hs : s ∈ sites f) {q : Clause Nat} (hq : q ∈ raw)
    (hit : (atCopy name s,false) ∈ q) : q.Perm ((sharedLink g paint s).relabel name)

abbrev sourceLiteral (name : Nat → Nat) (s : Site) : Lit :=
  moved name (original (reads s).1,(reads s).2)

private theorem finds_unique {A : Type} {test : A → Bool} {xs : List A} {x : A}
    (hx : x ∈ xs) (check : test x = true) (only : ∀ a ∈ xs, test a = true → a = x) :
    xs.find? test = some x := by
  cases view : xs.find? test with
  | none => exact ((List.find?_eq_none.mp view) x hx check).elim
  | some a =>
    have eq := only a (List.mem_of_find?_eq_some view) (List.find?_some view)
    rw [eq]

private theorem select_link {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} {name : Nat → Nat} (inj : Function.Injective name)
    {roles : List Nat} {k : Nat} (role : AssemblyRoles g paint f raw cs name roles k)
    {s : Site} (hs : s ∈ sites f)
    {q : Clause Nat} (perm : q.Perm ((sharedLink g paint s).relabel name)) :
    select roles (learned k raw) (atCopy name s) q = some (sourceLiteral name s) := by
  let a : Lit := sourceLiteral name s
  let p : Lit := moved name (sharedPort g (paint s))
  let c : Lit := (atCopy name s,false)
  have display : q.Perm [c,a,p] := perm
  have readA : a.1 ≠ c.1 := fun eq => original_ne_copy _ _ (inj eq)
  have readP : p.1 ≠ c.1 := fun eq => copy_ne_pad g _ _ _ (inj eq.symm)
  have unmarked : a.1 ∉ roles := role.original_off (reads s).1
  have markedPort : p.1 ∈ roles :=
    role.port_on s hs
  have readA' : readRole roles c.1 false q = some a := by
    apply finds_unique (display.mem_iff.mpr (by simp)) (by simp [readA,unmarked])
    intro l used check
    have row := display.mem_iff.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl | rfl
    · simp at check
    · rfl
    · simp [markedPort] at check
  have readP' : readRole roles c.1 true q = some p := by
    apply finds_unique (display.mem_iff.mpr (by simp)) (by simp [readP,markedPort])
    intro l used check
    have row := display.mem_iff.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl | rfl
    · simp at check
    · simp [unmarked] at check
    · rfl
  have both : sameLits q [(c.1,false),a,p] = true :=
    (sameLits_exact ..).mpr ⟨fun _ => display.mem_iff.mp,fun _ => display.mem_iff.mpr⟩
  have unit : (learned k raw).contains [opposite p] = true :=
    List.contains_iff_mem.mpr (role.unit s hs)
  change select roles (learned k raw) c.1 q = some a
  unfold select
  rw [readA',readP']
  simp only [Option.getD_some,both,unit,Bool.and_self,ite_true]

theorem follow_assembled_copy {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : SharedAssembly.Presented g paint f raw cs name)
    {roles : List Nat} {k : Nat} (role : AssemblyRoles g paint f raw cs name roles k)
    {s : Site} (hs : s ∈ sites f) :
    follow (raw,roles,learned k raw) (atCopy name s) = some (sourceLiteral name s) := by
  let options := raw.filterMap (select roles (learned k raw) (atCopy name s))
  obtain ⟨q,hq,perm⟩ := SharedAssembly.raw_row shown (SharedAssembly.wire_mem hs)
  have seen : sourceLiteral name s ∈ options := List.mem_filterMap.mpr ⟨q,hq,select_link inj role hs perm⟩
  change options.head? = _
  cases got : options.head? with
  | none => rw [List.head?_eq_none_iff.mp got] at seen; simp at seen
  | some l =>
    obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? got)
    exact hit.symm.trans (select_link inj role hs (role.owns_negative hs hr (select_uses_negative hit)))

private theorem project_hub {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : SharedAssembly.Presented g paint f raw cs name)
    {roles : List Nat} {k : Nat} (role : AssemblyRoles g paint f raw cs name roles k)
    {p : Indexed} (hp : p ∈ f.zipIdx)
    (width : p.1.length = 3) {q : Clause Nat} (perm : q.Perm ((core p).relabel name)) :
    ∃ out, projectRow (raw,roles,learned k raw) q = some out ∧
      out.Perm (p.1.relabel (name ∘ original)) := by
  let ctx : Context := (raw,roles,learned k raw)
  let projected := fun l : Lit => follow ctx l.1
  let target := p.1.relabel (name ∘ original)
  have clean : q.all (fun l => l.2 && !ctx.2.1.contains l.1) = true := by
    apply List.all_eq_true.mpr
    intro l hl
    have offered := perm.mem_iff.mp hl
    have nd (j : Nat) (hj : j < 3) : name (copy (p,j)) ∉ roles := role.copy_off (p,j) ((site_mem (s := (p,j))).mpr ⟨hp,hj⟩)
    simp only [core,Clause.relabel,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false,Prod.map,id] at offered
    rcases offered with rfl | rfl | rfl
    · simpa [ctx] using nd 0 (by decide)
    · simpa [ctx] using nd 1 (by decide)
    · simpa [ctx] using nd 2 (by decide)
  have expected : ((core p).relabel name).map projected = target.map some := by
    have one (j : Nat) (hj : j < 3) :
        follow ctx (atCopy name (p,j)) = some (sourceLiteral name (p,j)) :=
      follow_assembled_copy inj shown role ((site_mem (s := (p,j))).mpr ⟨hp,hj⟩)
    obtain ⟨a,b,c,spell⟩ := List.length_eq_three.mp width
    change [follow ctx (atCopy name (p,0)),follow ctx (atCopy name (p,1)),follow ctx (atCopy name (p,2))] =
      target.map some
    rw [one 0 (by decide),one 1 (by decide),one 2 (by decide)]
    simp [sourceLiteral,moved,reads,PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.read,spell,
      target,Clause.relabel,Prod.map,Function.comp_def]
  have options : (q.map projected).Perm (target.map some) := (perm.map projected).trans (expected ▸ .refl _)
  have readAll : (q.map projected).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro o ho
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (options.mem_iff.mp ho)
    rfl
  refine ⟨(q.map projected).filterMap id,?_,?_⟩
  · change (if q.all (fun l => l.2 && !ctx.2.1.contains l.1) && (q.map projected).all Option.isSome
        then some ((q.map projected).filterMap id) else none) = _
    rw [clean,readAll]
    rfl
  · simpa using options.filterMap id

private theorem project_wire {g : Gadget} {paint : Site → Nat} {raw : CNF Nat} {name : Nat → Nat}
    (k : Nat) (roles : List Nat) {s : Site} {q : Clause Nat} (perm : q.Perm ((sharedLink g paint s).relabel name)) :
    projectRow (raw,roles,learned k raw) q = none := by
  unfold projectRow
  dsimp only
  split
  · rename_i good
    have neg := move_mem perm (l := (copy s,false)) (by simp [sharedLink,baseLink])
    have bad := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 _ neg
    simp at bad
  · rfl

private theorem project_pad {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat} {name : Nat → Nat}
    {roles : List Nat} {k : Nat} (role : AssemblyRoles g paint f raw cs name roles k)
    {c : Nat} (hs : c ∈ cs) {r q : Clause Nat}
    (inside : r ∈ pad g c) (perm : q.Perm (r.relabel name)) :
    projectRow (raw,roles,learned k raw) q = none := by
  obtain ⟨l,hl,mark⟩ := role.pad_on hs inside perm
  unfold projectRow
  dsimp only
  split
  · rename_i good
    have bad := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 _ hl
    simp at bad
    exact (bad.2 mark).elim
  · rfl

private def witnessedRows (g : Gadget) (paint : Site → Nat) (f : CNF Nat) (cs : List Nat) (name : Nat → Nat) :
    List (Clause Nat × Option (Clause Nat)) :=
  f.zipIdx.map (fun p => (core p,some (p.1.relabel (name ∘ original)))) ++
    (sites f).map (fun s => (sharedLink g paint s,none)) ++
    cs.flatMap (fun c => (pad g c).map (fun r => (r,none)))

private theorem retain_related {xs : CNF Nat} {ys : List (Clause Nat × Option (Clause Nat))}
    {project : Clause Nat → Option (Clause Nat)} {name : Nat → Nat}
    (related : List.Forall₂ (fun q t => q.Perm (t.1.relabel name)) xs ys)
    (check : ∀ t ∈ ys, ∀ q, q.Perm (t.1.relabel name) →
      match t.2 with
      | none => project q = none
      | some p => ∃ out, project q = some out ∧ out.Perm p) :
    List.Forall₂ List.Perm (xs.filterMap project) (ys.filterMap Prod.snd) := by
  induction related with
  | nil => exact .nil
  | @cons q t _ _ perm _ ih =>
    have each := ih (fun r hr => check r (List.mem_cons_of_mem _ hr))
    have one := check t (List.mem_cons_self ..) q perm
    obtain ⟨r,b⟩ := t
    cases b with
    | none =>
      change project q = none at one
      rw [List.filterMap_cons_none one]
      exact each
    | some out =>
      obtain ⟨p,h,permuted⟩ := one
      simpa [h] using List.Forall₂.cons permuted each

/-- Reconstruct the source on an assembly, preserving variable renaming
    and any clause or literal permutation. -/
theorem prepare_assembled_arranged {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} (name : Nat ↪ Nat) (width : f.IsExactThreeDistinct) {k : Nat}
    (view : Arranged raw ((assemble g paint f cs).relabel name))
    {roles : List Nat} (role : AssemblyRoles g paint f raw cs name roles k) :
    Arranged (raw.filterMap (projectRow (raw,roles,learned k raw))) (f.relabel (name ∘ original)) := by
  have shown := SharedAssembly.presents view
  obtain ⟨rs,perm,each⟩ := view
  have sameRows : (witnessedRows g paint f cs name).map (fun t => t.1.relabel name) =
      (assemble g paint f cs).relabel name := by
    simp [witnessedRows,assemble,CNF.relabel,List.map_map,
      List.map_flatMap,Function.comp_def]
  have targets : (witnessedRows g paint f cs name).filterMap Prod.snd =
      f.relabel (name ∘ original) := by
    have empty : cs.flatMap (fun _ => ([] : CNF Nat)) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp [witnessedRows,CNF.relabel,List.filterMap_map,List.filterMap_flatMap,Function.comp_def,empty]
    exact (List.map_map ..).symm.trans (congrArg (List.map _) (List.zipIdx_map_fst 0 f))
  refine ⟨rs.filterMap (projectRow (raw,roles,learned k raw)),perm.filterMap _,?_⟩
  rw [← targets]
  apply retain_related (name := name) (List.forall₂_map_right_iff.mp (sameRows.symm ▸ each))
  intro t used q row
  simp only [witnessedRows,List.mem_append,List.mem_map,List.mem_flatMap] at used
  rcases used with (⟨p,hp,rfl⟩ | ⟨s,hs,rfl⟩) | ⟨s,hs,r,hr,rfl⟩
  · exact project_hub name.injective shown role hp (width _ (List.fst_mem_of_mem_zipIdx hp)).1 row
  · exact project_wire k roles row
  · exact project_pad role hs hr row

theorem prepare_with_arranged {g : Gadget} {f raw : CNF Nat} (name : Nat ↪ Nat)
    (width : f.IsExactThreeDistinct) {k : Nat} (cap : g.formula.numVars ≤ k)
    (view : Arranged raw ((Encoding.encode g f).relabel name))
    {roles : List Nat} (role : Roles g f raw name roles) :
    Arranged (raw.filterMap (projectRow (raw,roles,learned k raw))) (f.relabel (name ∘ original)) := by
  let shown : Presented g f raw name :=
    ⟨fun _ used => ChainMatching.Layout.row_forward view used,fun _ used => by
      obtain ⟨r,hr,perm⟩ := ChainMatching.Layout.row_back view used
      exact ⟨r,hr,perm.symm⟩⟩
  have assembly := view
  rw [SharedAssembly.old_assemble] at assembly
  apply prepare_assembled_arranged name width assembly
  refine ⟨role.original_off,role.copy_off,role.port_on,?_,?_,role.owns_negative⟩
  · intro s hs
    exact port_is_learned name.injective shown hs cap
  · intro c hc r q hr perm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    exact role.pad_on hs hr perm

theorem prepare_arranged {g : Gadget} {f raw : CNF Nat} (name : Nat ↪ Nat)
    (width : f.IsExactThreeDistinct) {k : Nat} (cap : (buffered g).formula.numVars ≤ k)
    (view : Arranged raw ((Encoding.encode (buffered g) f).relabel name)) :
    Arranged (prepare k raw) (f.relabel (name ∘ original)) := by
  let shown : Presented (buffered g) f raw name :=
    ⟨fun _ used => ChainMatching.Layout.row_forward view used,fun _ used => by
      obtain ⟨r,hr,perm⟩ := ChainMatching.Layout.row_back view used
      exact ⟨r,hr,perm.symm⟩⟩
  exact prepare_with_arranged name width cap view
    ⟨no_original_mark name.injective shown,
      fun s _ => no_copy_mark name.injective shown s,
      fun _ hs => buffered_mark name.injective shown hs (Padding.port_center g),
      fun hs => pad_has_mark name.injective shown hs,
      fun hs => copy_negative_owner name.injective shown hs⟩

#print axioms prepare_assembled_arranged
#print axioms prepare_arranged
#print axioms prepare_with_arranged

end CanonicalResidual.LocalBinary.RelationalPorts
