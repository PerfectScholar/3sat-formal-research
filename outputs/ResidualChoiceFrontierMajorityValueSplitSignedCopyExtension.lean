import ResidualChoiceFrontierMajorityValueSplitSignedCopies

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies

structure Site where
  name : Nat
  pin : Nat
  turn : Bool

def firstSite (r : Local) : Site := ⟨r.1.1,r.2.1.1,r.2.2.1⟩
def middleSite (r : Local) : Site := ⟨r.1.2.1,r.2.1.2.1,r.2.2.2.1⟩
def finalSite (r : Local) : Site := ⟨r.1.2.2,r.2.1.2.2,r.2.2.2.2⟩

def sites (r : Local) : List Site := [firstSite r,middleSite r,finalSite r]

def demands (r : Local) : List (Site × Site) :=
  [(firstSite r,finalSite r),(middleSite r,middleSite r),(finalSite r,firstSite r)]

theorem demands_read (r : Local) (a : Assignment) (b : Nat → Bool) (model : eval (table r) a = true)
    (read : ∀ s ∈ sites r,decode (a s.pin) = b s.name) {u v : Site} (used : (u,v) ∈ demands r) :
    a u.pin = switch u.turn (code (b u.name) (b v.name)) := by
  have one := read (firstSite r) List.mem_cons_self
  have two := read (middleSite r) (by simp [sites])
  have three := read (finalSite r) (by simp [sites])
  have ⟨_,x,y,z⟩ := (table_exact r a).mp model
  change decode (a r.2.1.1) = b r.1.1 at one
  change decode (a r.2.1.2.1) = b r.1.2.1 at two
  change decode (a r.2.1.2.2) = b r.1.2.2 at three
  simp only [one,two,three] at x y z
  simp only [demands,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
  rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact x
  · exact y
  · exact z

private theorem source_demand {f : Layout} {x y : Nat} (h : (x,y) ∈ requests (source f)) :
    ∃ r ∈ f,∃ u v,(u,v) ∈ demands r ∧ u.name = x ∧ v.name = y := by
  obtain ⟨t,on,used⟩ := List.mem_flatMap.mp h
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp on
  change (x,y) ∈ ((demands r).map fun (s : Site × Site) => (s.1.name,s.2.name)) at used
  obtain ⟨⟨u,v⟩,d,eq⟩ := List.mem_map.mp used
  exact ⟨r,seen,u,v,d,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2⟩

def Reads (origin : Nat → Nat) (a : Assignment) (b : Nat → Bool) : Prop :=
  ∀ x,decode (a (origin x)) = b x

def Tracks (f : Layout) (origin : Nat → Nat) (R : Assignment → Prop) : Prop :=
  ∀ a,R a → ∀ r ∈ f,∀ s ∈ sites r,decode (a s.pin) = decode (a (origin s.name))

def Includes (f : Layout) (R : Assignment → Prop) : Prop :=
  ∀ a,R a → ∀ r ∈ f,eval (table r) a = true

def Projects (origin : Nat → Nat) (R : Assignment → Prop) (b : Nat → Bool) : Prop :=
  ∃ a,R a ∧ Reads origin a b

def Covers (f : Layout) (origin : Nat → Nat) (R : Assignment → Prop) : Prop :=
  ∀ b,Source (source f) b → Projects origin R b

def EndpointTies (op : Operations) (f : Layout) : Prop :=
  ∀ r ∈ f,SignedBarrier.EscapeTie op (firstSite r).pin ∧ SignedBarrier.EscapeTie op (finalSite r).pin

private theorem phase_probe (op : Operations) (p : Nat) (tie : SignedBarrier.EscapeTie op p)
    (turn b : Bool) : decode (op.apply p (switch turn (code false b)) (switch turn before) escape) = b := by
  cases b
  · change decode (op.apply p (switch turn before) (switch turn before) escape) = false
    rw [op.left,switch_reads,decode_before]
  · change decode (op.apply p (switch turn after) (switch turn before) escape) = true
    have ne (turn : Bool) : switch turn after ≠ switch turn before ∧
        switch turn after ≠ escape ∧ switch turn before ≠ escape := by cases turn <;> decide
    rw [tie _ _ _ (ne turn).1 (ne turn).2.1 (ne turn).2.2,decode_escape]

private theorem demands_probe {op : Operations} {f : Layout} {origin : Nat → Nat} {R : Assignment → Prop}
    (tracks : Tracks f origin R) (blocks : Includes f R) (ties : EndpointTies op f)
    {a off on : Assignment} {b : Nat → Bool} (ha : R a) (hOff : R off) (hOn : R on)
    (reads : Reads origin a b) (offReads : Reads origin off (fun _ => false))
    (onReads : Reads origin on (fun _ => true)) {r : Local} (present : r ∈ f)
    {u v : Site} (used : (u,v) ∈ demands r) (disabled : b u.name = false) :
    decode (combineBy op a off on u.pin) = b v.name := by
  have codeOf {a : Assignment} {b : Nat → Bool} (good : R a) (read : Reads origin a b) :=
    demands_read r a b (blocks a good r present)
      (fun s hs => (tracks a good r present s hs).trans (read s.name)) used
  have aCode := codeOf ha reads
  have oCode : off u.pin = switch u.turn before := codeOf hOff offReads
  have tCode : on u.pin = escape := (codeOf hOn onReads).trans (switch_escape _)
  change decode (op.apply u.pin (a u.pin) (off u.pin) (on u.pin)) = _
  rw [aCode,oCode,tCode,disabled]
  simp only [demands,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
  rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact phase_probe op _ (ties r present).1 _ _
  · rw [disabled]
    change decode (op.apply _ (switch _ before) (switch _ before) escape) = false
    rw [op.left,switch_reads,decode_before]
  · exact phase_probe op _ (ties r present).2 _ _

/-- Extra constraints and auxiliary variables cannot remove a conflict between two
phase demands while retaining every source model and equal decoded copies. -/
theorem faithful_of_extension {op : Operations} {f : Layout} {origin : Nat → Nat} {R : Assignment → Prop}
    (closed : ClosedBy op R) (tracks : Tracks f origin R) (blocks : Includes f R)
    (ties : EndpointTies op f) (covers : Covers f origin R) : Faithful (source f) := by
  have flat (value : Bool) : Source (source f) (fun _ => value) := fun _ _ => .inl rfl
  obtain ⟨off,hOff,rOff⟩ := covers (fun _ => false) (flat false)
  obtain ⟨on,hOn,rOn⟩ := covers (fun _ => true) (flat true)
  intro b
  rw [lift_exact]
  refine ⟨And.left,fun good => ⟨good,?_⟩⟩
  obtain ⟨a,ha,reads⟩ := covers b good
  let probe := combineBy op a off on
  have valid : R probe := closed _ _ _ ha hOff hOn
  intro x y z xy xz offBit
  obtain ⟨r,hr,u,v,d,ux,vy⟩ := source_demand xy
  obtain ⟨s,hs,u',v',d',ux',vz⟩ := source_demand xz
  have onSite {r : Local} {u v : Site} (d : (u,v) ∈ demands r) : u ∈ sites r := by
    simp only [demands,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at d
    rcases d with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [sites]
  have read (r : Local) (hr : r ∈ f) (u : Site) (live : u ∈ sites r) (eq : u.name = x) :
      decode (probe u.pin) = decode (probe (origin x)) := by
    simpa only [eq] using tracks probe valid r hr u live
  have vBit : decode (probe u.pin) = b y := by
    rw [← vy]
    exact demands_probe tracks blocks ties ha hOff hOn reads rOff rOn hr d (ux.symm ▸ offBit)
  have vBit' : decode (probe u'.pin) = b z := by
    rw [← vz]
    exact demands_probe tracks blocks ties ha hOff hOn reads rOff rOn hs d' (ux'.symm ▸ offBit)
  exact vBit.symm.trans ((read r hr u (onSite d) ux).trans
    ((read s hs u' (onSite d') ux').symm.trans vBit'))

theorem phaseRule_ties (f : Layout) : EndpointTies phaseRule f := fun _ _ =>
  ⟨SignedBarrier.phaseRule_escape_tie _,SignedBarrier.phaseRule_escape_tie _⟩

def tableLinks (origin : Nat → Nat) (r : Local) : Network :=
  (sites r).map fun s => link (origin s.name) s.pin s.turn

def compiled (f : Layout) (origin : Nat → Nat) : Network :=
  f.map table ++ f.flatMap (tableLinks origin)

theorem compiled_closed (f : Layout) (origin : Nat → Nat) :
    ∀ t ∈ compiled f origin,TableClosedBy phaseRule t := by
  intro t used
  rcases List.mem_append.mp used with blocks | links
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp blocks
    exact table_closed r
  · obtain ⟨r,_,rel⟩ := List.mem_flatMap.mp links
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp rel
    exact link_closed (origin s.name) s.pin s.turn

theorem compiled_includes (f : Layout) (origin : Nat → Nat) : Includes f (Holds (compiled f origin)) :=
  fun _ holds _ used => holds _ (List.mem_append_left _ (List.mem_map_of_mem used))

theorem compiled_tracks (f : Layout) (origin : Nat → Nat) : Tracks f origin (Holds (compiled f origin)) := by
  intro a holds r seen s on
  have eq := (link_exact (origin s.name) s.pin s.turn a).mp (holds _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨r,seen,List.mem_map_of_mem on⟩)))
  rw [eq,switch_reads]

def Fits (f : Layout) (origin : Nat → Nat) (owner : Nat → Nat × Bool) : Prop :=
  (∀ v,owner (origin v) = (v,false)) ∧
    ∀ r ∈ f,∀ s ∈ sites r,owner s.pin = (s.name,s.turn)

theorem compiled_projects_of_lift {f : Layout} {origin : Nat → Nat} {owner : Nat → Nat × Bool}
    (fits : Fits f origin owner) {b : Nat → Bool} (lift : Lifts (source f) b) :
    Projects origin (Holds (compiled f origin)) b := by
  obtain ⟨raw,rawOK,reads⟩ := lift
  let a (p : Nat) : Value := switch (owner p).2 (raw ((owner p).1))
  have atRoot (v : Nat) : a (origin v) = raw v := by simp [a,fits.1 v]
  have atSite (r : Local) (hr : r ∈ f) (s : Site) (used : s ∈ sites r) :
      a s.pin = switch s.turn (raw s.name) := by simp [a,fits.2 r hr s used]
  refine ⟨a,fun t used => ?_,fun x => (congrArg decode (atRoot x)).trans (reads x)⟩
  rcases List.mem_append.mp used with block | guard
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp block
    have x := atSite r seen (firstSite r) List.mem_cons_self
    have y := atSite r seen (middleSite r) (by simp [sites])
    have z := atSite r seen (finalSite r) (by simp [sites])
    have plain := rawOK (SignedSharing.block r.1) (List.mem_map_of_mem (List.mem_map_of_mem seen))
    apply (table_exact r a).mpr
    change a r.2.1.1 = switch r.2.2.1 (raw r.1.1) at x
    change a r.2.1.2.1 = switch r.2.2.2.1 (raw r.1.2.1) at y
    change a r.2.1.2.2 = switch r.2.2.2.2 (raw r.1.2.2) at z
    obtain ⟨sourceOK,first,mid,last⟩ := (block_exact r.1 raw).mp plain
    simp only [localCodes,x,y,z,switch_reads]
    exact ⟨sourceOK,congrArg (switch _) first,congrArg (switch _) mid,congrArg (switch _) last⟩
  · obtain ⟨r,seen,edge⟩ := List.mem_flatMap.mp guard
    obtain ⟨s,on,rfl⟩ := List.mem_map.mp edge
    exact (link_exact ..).mpr ((atSite r seen s on).trans (congrArg (switch s.turn) (atRoot s.name).symm))

theorem compiled_direction {f : Layout} {origin : Nat → Nat} {b : Nat → Bool}
    (existsLift : Projects origin (Holds (compiled f origin)) b) : Source (source f) b := by
  obtain ⟨a,good,read⟩ := existsLift
  intro t used
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
  have bit (s : Site) (hs : s ∈ sites r) := ((compiled_tracks f origin) a good r seen s hs).trans (read s.name)
  have p := bit (firstSite r) List.mem_cons_self
  have q := bit (middleSite r) (by simp [sites])
  have s := bit (finalSite r) (by simp [sites])
  have clause := ((table_exact r a).mp (compiled_includes f origin a good r seen)).1
  exact clause.imp (fun h => p.symm.trans (h.trans q)) (fun h => p.symm.trans (h.trans s))

theorem compiled_faithful_iff {f : Layout} {origin : Nat → Nat} {owner : Nat → Nat × Bool}
    (fits : Fits f origin owner) :
    (∀ b,Projects origin (Holds (compiled f origin)) b ↔ Source (source f) b) ↔ Faithful (source f) := by
  constructor
  · intro all
    exact faithful_of_extension (holds_closed_by (compiled_closed f origin)) (compiled_tracks f origin)
      (compiled_includes f origin) (phaseRule_ties f) (fun b => (all b).mpr)
  · intro plain b
    exact ⟨compiled_direction,fun src => compiled_projects_of_lift fits ((plain b).mpr src)⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies
