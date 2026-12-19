import ResidualBinaryTorsoPathIndexed

/-! Recover an ordered three-name bag chain by walking through the actual
names. Pending rows that share the current incoming name are removed together. -/
namespace CanonicalResidual.BinaryTorsoPath.Discovery

open Cslib.Logic.PL Cslib.Complexity

abbrev Key := List Nat
abbrev Keys := List Key
abbrev Ports := Nat × Nat
abbrev Triple := Nat × Nat × Nat
abbrev Walk := Nat × Keys × List Triple

def slots (t : Triple) : Key := [t.1,t.2.1,t.2.2]

def fullKey (k : Key) : Bool := (k.length == 3) && decide k.Nodup

def rawKeys (f : CNF Nat) : Keys := (f.map (List.map Prod.fst)).filter fullKey

def rowFits (t : Triple) (r : Clause Nat) : Bool := fits (t,[r])

def attach (f : CNF Nat) (t : Triple) : Cell := (t,f.filter (rowFits t))

def pending (v : Nat) (ks : Keys) : Keys := ks.filter fun k => !(k.contains v)

def nextPort (last : Nat) (rest : Keys) (k : Key) : Nat :=
  (k.find? fun v => rest.any (fun s => s.contains v)).getD last

def privatePort (first next : Nat) (k : Key) : Nat :=
  (k.find? fun v => v != first && v != next).getD first

def consume (last : Nat) (s : Walk) (k : Key) : Walk :=
  let rest := pending s.1 s.2.1
  let next := nextPort last rest k
  (next,rest,(s.1,privatePort s.1 next k,next) :: s.2.2)

def step (last : Nat) (s : Walk) : Walk :=
  (s.2.1.find? fun k => k.contains s.1).elim s (consume last s)

def trace (ks : Keys) (e : Ports) : List Triple :=
  (((step e.2)^[ks.length] (e.1,ks,[])).2.2).reverse

def endpointNames (ks : Keys) : List Nat := (0 :: ks.flatten).dedup

def ends (ks : Keys) : List Ports :=
  let ns := endpointNames ks
  ns.flatMap fun a => ns.map fun b => (a,b)

def propose (f : CNF Nat) (ks : Keys) (e : Ports) : Option Bool :=
  solve (f,(e.1,e.2,(trace ks e).map (attach f)))

def attempt (f : CNF Nat) : Option Bool :=
  let ks := rawKeys f
  (ends ks).findSome? (propose f ks)

def Matches (gs : List Cell) (ks : Keys) : Prop :=
  (∀ k ∈ ks, ∃ g ∈ gs, k.Perm (slots g.1)) ∧
  (∀ g ∈ gs, ∃ k ∈ ks, k.Perm (slots g.1))

def HasChain (f : CNF Nat) : Prop :=
  ∃ first last gs, Valid first last gs ∧ Matches gs (rawKeys f) ∧
    ∀ r ∈ f, ∃ g ∈ gs, rowFits g.1 r = true

theorem scoped_exact (t : Triple) (r : Clause Nat) :
    rowFits t r = true ↔ ∀ l ∈ r,l.1 ∈ slots t := by
  simp [rowFits,fits,rows,slots,left,mid,right,List.all_eq_true,Bool.or_eq_true,or_assoc]

private theorem slot_in_names {first last : Nat} {gs : List Cell}
    (ok : Valid first last gs) {g : Cell} (hg : g ∈ gs)
    {v : Nat} (hv : v ∈ slots g.1) : v ∈ names first gs := by
  induction gs generalizing first with
  | nil => exact (List.not_mem_nil hg).elim
  | cons h tail ih =>
    obtain ⟨hl,_,ht,_,_⟩ := valid_cons ok
    rcases List.mem_cons.mp hg with rfl | hg
    · change v ∈ first :: mid g :: names (right g) tail
      simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with hv | hv | hv
      · exact List.mem_cons.mpr (.inl (hv.trans hl))
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl hv))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl hv)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih ht hg))

private theorem find_value {α : Type} {xs : List α} {test : α → Bool}
    {a : α} (hit : a ∈ xs) (yes : test a = true)
    (uniq : ∀ b ∈ xs,test b = true → b = a) :
    xs.find? test = some a := by
  cases h : xs.find? test with
  | none => exact ((List.find?_eq_none.mp h) a hit yes).elim
  | some b => exact congrArg some (uniq b (List.mem_of_find?_eq_some h) (List.find?_some h))

theorem peel_matches {first last : Nat} {g : Cell} {gs : List Cell} {ks : Keys}
    (ok : Valid first last (g :: gs)) (m : Matches (g :: gs) ks) :
    Matches gs (pending first ks) := by
  obtain ⟨hl,_,tail,away,_⟩ := valid_cons ok
  have awayTail : first ∉ names (right g) gs := fun p => away (List.mem_cons_of_mem _ p)
  constructor
  · intro k hk
    obtain ⟨mem,off⟩ := List.mem_filter.mp hk
    obtain ⟨h,hh,hperm⟩ := m.1 k mem
    rcases List.mem_cons.mp hh with rfl | got
    · have on : first ∈ k := hperm.mem_iff.mpr (List.mem_cons.mpr (.inl hl.symm))
      simp [on] at off
    · exact ⟨h,got,hperm⟩
  · intro h hh
    obtain ⟨k,hk,hperm⟩ := m.2 h (List.mem_cons_of_mem _ hh)
    have off : first ∉ k := fun got => awayTail (slot_in_names tail hh (hperm.mem_iff.mp got))
    exact ⟨k,List.mem_filter.mpr ⟨hk,by simp [off]⟩,hperm⟩

theorem peel_step {first last : Nat} {g : Cell} {gs : List Cell} {ks : Keys} (acc : List Triple)
    (ok : Valid first last (g :: gs)) (m : Matches (g :: gs) ks) :
    step last (first,ks,acc) = (right g,pending first ks,g.1 :: acc) ∧
      (pending first ks).length < ks.length := by
  obtain ⟨hl,_,tail,away,awayMid⟩ := valid_cons ok
  have awayTail : first ∉ names (right g) gs := fun p => away (List.mem_cons_of_mem _ p)
  have memRight : right g ∈ names (right g) gs := List.mem_cons_self
  have lm : mid g ≠ first := fun e => away (List.mem_cons.mpr (.inl e.symm))
  have mr : mid g ≠ right g := fun e => awayMid (e ▸ memRight)
  obtain ⟨head,hmem,hperm⟩ := m.2 g List.mem_cons_self
  have matchesFirst : first ∈ head := hperm.mem_iff.mpr (List.mem_cons.mpr (.inl hl.symm))
  have existsPick : (ks.find? fun k => k.contains first).isSome = true := by
    cases h : ks.find? (fun k => k.contains first) with
    | some k => rfl
    | none =>
      have p := List.find?_eq_none.mp h head hmem
      simp [matchesFirst] at p
  obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp existsPick
  have kMem := List.mem_of_find?_eq_some found
  have containsFirst : first ∈ k := by
    have p := List.find?_some (p := fun (k : Key) => k.contains first) found
    simpa using p
  obtain ⟨h,hh,hperm⟩ := m.1 k kMem
  have eq : h = g := by
    rcases List.mem_cons.mp hh with hEq | other
    · exact hEq
    · exact (awayTail (slot_in_names tail other (hperm.mem_iff.mp containsFirst))).elim
  subst h
  have mem k' : k' ∈ k ↔ k' = first ∨ k' = mid g ∨ k' = right g := by
    rw [hperm.mem_iff]
    simp [slots,← hl,left,mid,right]
  let rest := pending first ks
  have restMatch := peel_matches ok m
  have tests (v : Nat) :
      (rest.any fun s => s.contains v) = true ↔ ∃ s ∈ rest,v ∈ s := by
    simp [List.any_eq_true]
  have testUnique (v : Nat) (hv : v ∈ k) (hyes : (rest.any fun s => s.contains v) = true) :
      v = right g := by
    obtain ⟨s,hs,vs⟩ := (tests v).mp hyes
    obtain ⟨bag,hbag,perm⟩ := restMatch.1 s hs
    have seen := slot_in_names tail hbag (perm.mem_iff.mp vs)
    rcases (mem v).mp hv with rfl | rfl | rfl
    · exact (awayTail seen).elim
    · exact (awayMid seen).elim
    · rfl
  have rightFind : nextPort last rest k = right g := by
    cases gs with
    | nil =>
      have noMem (s : Key) (hs : s ∈ rest) : False := by
        obtain ⟨bag,hbag,_⟩ := restMatch.1 s hs
        exact List.not_mem_nil hbag
      have erased : rest = [] := List.eq_nil_iff_forall_not_mem.mpr noMem
      have hend : last = right g := by simpa [aligned] using tail.2.1
      have nothing : k.find? (fun v => rest.any fun s => s.contains v) = none :=
        List.find?_eq_none.mpr (fun v _ => by simp [erased])
      rw [nextPort,nothing]
      exact hend
    | cons b bs =>
      obtain ⟨bl,_,_,_,_⟩ := valid_cons tail
      obtain ⟨s,hs,hp⟩ := restMatch.2 b List.mem_cons_self
      have pass := (tests (right g)).mpr ⟨s,hs,hp.mem_iff.mpr (List.mem_cons.mpr (.inl bl.symm))⟩
      have foundRight := find_value ((mem (right g)).mpr (.inr (.inr rfl))) pass testUnique
      rw [nextPort,foundRight]
      rfl
  have midFind : privatePort first (right g) k = mid g := by
    have res := find_value (test := fun v => v != first && v != right g)
      ((mem (mid g)).mpr (.inr (.inl rfl)))
      (by simp [lm,mr] : (mid g != first && mid g != right g) = true) (by
        intro v hv pass
        have different : v ≠ first ∧ v ≠ right g := by
          simpa [Bool.and_eq_true] using pass
        exact ((mem v).mp hv).resolve_left different.1 |>.resolve_right different.2)
    rw [privatePort,res]
    rfl
  constructor
  · change (ks.find? (fun k => k.contains first)).elim (first,ks,acc) (consume last (first,ks,acc)) = _
    rw [found]
    change (nextPort last rest k,rest,(first,privatePort first (nextPort last rest k) k,
      nextPort last rest k) :: acc) = _
    have tEq : (first,mid g,right g) = g.1 := by rw [← hl]; rfl
    rw [rightFind,midFind,tEq]
  · apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨k,kMem,by simp [containsFirst]⟩

theorem iterate_follows {first last : Nat} {gs : List Cell} {ks : Keys} (acc : List Triple)
    (ok : Valid first last gs) (m : Matches gs ks) (fuel : Nat) (enough : ks.length ≤ fuel) :
    (step last)^[fuel] (first,ks,acc) = (last,[],(gs.map Prod.fst).reverse ++ acc) := by
  induction gs generalizing first ks acc fuel with
  | nil =>
    have eq : first = last := by simpa [aligned] using ok.2.1.symm
    have empty : ks = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨g,hg,_⟩ := m.1 k hk
      exact List.not_mem_nil hg
    subst first
    subst ks
    have stopped : step last (last,[],acc) = (last,[],acc) := rfl
    simpa using Function.iterate_fixed stopped fuel
  | cons g gs ih =>
    have ⟨walks,decreases⟩ := peel_step acc ok m
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Function.iterate_succ_apply,walks,
        ih (g.1 :: acc) (valid_cons ok).2.2.1 (peel_matches ok m) fuel (by omega)]
      simp [List.reverse_cons,List.append_assoc]

theorem trace_exact {first last : Nat} {gs : List Cell} {ks : Keys}
    (ok : Valid first last gs) (m : Matches gs ks) :
    trace ks (first,last) = gs.map Prod.fst := by
  unfold trace
  rw [iterate_follows [] ok m ks.length le_rfl]
  simp

private theorem attach_covers (f : CNF Nat) (gs : List Cell) (r : Clause Nat) :
    r ∈ formula ((gs.map Prod.fst).map (attach f)) ↔
      r ∈ f ∧ ∃ g ∈ gs, rowFits g.1 r = true := by
  simp only [formula,List.flatMap_map,List.mem_flatMap,attach,rows,List.mem_filter]
  constructor
  · rintro ⟨g,h,hr,fit⟩
    exact ⟨hr,g,h,fit⟩
  · rintro ⟨hr,g,h,fit⟩
    exact ⟨g,h,hr,fit⟩

private theorem reattach_valid {first last : Nat} {gs : List Cell} (f : CNF Nat)
    (ok : Valid first last gs) :
    Valid first last ((gs.map Prod.fst).map (attach f)) := by
  rcases ok with ⟨unique,order,_⟩
  refine ⟨?_,?_,?_⟩
  · simpa [names,List.flatMap_map,attach,mid,right] using unique
  · change gs.map (fun g : Cell => g.1.1) ++ [last] =
      first :: gs.map (fun g : Cell => g.1.2.2) at order
    simpa only [aligned,List.map_map,Function.comp_def,attach,left,right] using order
  · intro g hg
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
    apply List.all_eq_true.mpr
    intro r hr
    have h : rowFits t r = true := (List.mem_filter.mp hr).2
    simpa only [rowFits,fits,rows,List.all_cons,List.all_nil,Bool.and_true,attach,left,mid,right] using h

theorem endpoints_mem {first last : Nat} {gs : List Cell} {ks : Keys}
    (ok : Valid first last gs) (m : Matches gs ks) :
    (first,last) ∈ ends ks ∨ gs = [] := by
  cases gs with
  | nil => exact .inr rfl
  | cons g gs =>
    obtain ⟨k,hk,hp⟩ := m.2 g List.mem_cons_self
    have hf : first ∈ ks.flatten := List.mem_flatten.mpr
      ⟨k,hk,hp.mem_iff.mpr (List.mem_cons.mpr (.inl (valid_cons ok).1.symm))⟩
    have lastOccurs {s : Nat} {rest : List Cell} (nonempty : rest ≠ []) (al : aligned s last rest) :
        ∃ h ∈ rest,last ∈ slots h.1 := by
      induction rest generalizing s with
      | nil => contradiction
      | cons h rest ih =>
        have tail : aligned (right h) last rest := (List.cons.inj
          (show left h :: (rest.map left ++ [last]) = s :: right h :: rest.map right from al)).2
        cases rest with
        | nil =>
          have eq : last = right h := by simpa [aligned] using tail
          exact ⟨h,List.mem_cons_self,by simp [slots,right,eq]⟩
        | cons b bs =>
          obtain ⟨h',hMem,hLast⟩ := ih (by simp) tail
          exact ⟨h',List.mem_cons_of_mem _ hMem,hLast⟩
    obtain ⟨b,hb,bl⟩ := lastOccurs (by simp) ok.2.1
    obtain ⟨l,hl,lp⟩ := m.2 b hb
    have he : last ∈ ks.flatten := List.mem_flatten.mpr ⟨l,hl,lp.mem_iff.mpr bl⟩
    exact .inl (List.mem_flatMap.mpr ⟨first,List.mem_dedup.mpr (List.mem_cons_of_mem _ hf),
      List.mem_map.mpr ⟨last,List.mem_dedup.mpr (List.mem_cons_of_mem _ he),rfl⟩⟩)

theorem propose_complete {f : CNF Nat} {first last : Nat} {gs : List Cell}
    (ok : Valid first last gs) (m : Matches gs (rawKeys f))
    (cover : ∀ r ∈ f, ∃ g ∈ gs, rowFits g.1 r = true) :
    ∃ b, propose f (rawKeys f) (first,last) = some b := by
  rw [propose,trace_exact ok m]
  obtain ⟨b,h,_⟩ := solve_certified (p := (first,last,(gs.map Prod.fst).map (attach f))) (reattach_valid f ok)
    (fun r => ⟨fun hr => (attach_covers f gs r).mpr ⟨hr,cover r hr⟩,
      fun hr => ((attach_covers f gs r).mp hr).1⟩)
  exact ⟨b,h⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (out : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨e,_,answer⟩ := List.exists_of_findSome?_eq_some out
  exact solve_exact answer

theorem attempt_complete {f : CNF Nat} (shape : HasChain f) :
    ∃ b, attempt f = some b ∧ (b = true ↔ f.Satisfiable) := by
  obtain ⟨first,last,gs,ok,m,cover⟩ := shape
  cases h : attempt f with
  | some b => exact ⟨b,rfl,attempt_exact h⟩
  | none =>
    have miss := List.findSome?_eq_none_iff.mp h
    rcases endpoints_mem ok m with used | rfl
    · obtain ⟨b,hb⟩ := propose_complete ok m cover
      rw [miss _ used] at hb
      contradiction
    · have empty : f = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro r hr
        obtain ⟨g,hg,_⟩ := cover r hr
        exact List.not_mem_nil hg)
      subst f
      have atZero : (0,0) ∈ ends (rawKeys []) := by decide
      have evalZero : propose [] (rawKeys []) (0,0) = some true := rfl
      rw [miss _ atZero] at evalZero
      contradiction

end CanonicalResidual.BinaryTorsoPath.Discovery
