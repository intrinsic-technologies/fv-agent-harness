import Harness.Proofs.ToolsSharedResolve

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Edit Table Handle Binding put)

variable {m m' : Ram} {s : Workspace.State} {x y : FsNames} {op : KernelOp}
  {i : Inode} {u : Slot} {t : Table} {w : Owner} {d fd : Nat} {h : Handle}
  {e : Workspace.Event}

def Link (t : Table) (w : Owner) (d : Nat) (i : Inode) :=
  ∃ fd h, t.slots w fd = some d ∧ t.descriptions d = some h ∧ h.inode = i

theorem positionLink {who : Owner} {atFd pos : Nat}
    (h : Link (t.position who atFd pos) w d i) : Link t w d i := by
  unfold Table.position at h
  split at h
  · exact h
  · obtain ⟨fd,file,slot,desc,id⟩ := h
    simp only [put] at desc
    split at desc
    · obtain ⟨old,eq,rfl⟩ := Option.map_eq_some_iff.mp desc
      subst d
      exact ⟨fd,old,slot,eq,id⟩
    · exact ⟨fd,file,slot,desc,id⟩

theorem bindSlot {who : Owner} {atFd : Nat} {key : Option Nat}
    (h : (t.bind who atFd key).slots w fd = some d) :
    t.slots w fd = some d ∨ key = some d := by
  simp only [Table.bind,put] at h
  split at h
  · subst w
    rw [put] at h
    split at h
    · exact .inr h
    · exact .inl h
  · exact .inl h

def LinkSource (t : Table) (e : Workspace.Event) (w : Owner) (d : Nat) (i : Inode) :=
  Link t w d i ∨ (e.op.isSome ∧ Link t e.request.owner d i) ∨
    ∃ fd path flags mode b, e.op = some (.openFile fd path flags mode) ∧
      e.target = some b ∧ b.file.inode = i

private theorem createSlots (t : Table) (b : Binding) (md : Nat) :
    (t.create b md).slots = t.slots ∧ (t.create b md).descriptions = t.descriptions := by
  unfold Table.create
  split <;> exact ⟨rfl,rfl⟩

theorem linkSource {clock : Nat} (hit : Link (Workspace.advance t clock e) w d i) :
    LinkSource t e w d i := by
  unfold Workspace.advance at hit
  split at hit <;> try exact .inl hit
  all_goals try exact .inl (positionLink hit)
  · rename_i fd path flags md b hop target
    obtain ⟨n,file,slot,desc,id⟩ := hit
    change ((t.create b md).bind e.request.owner fd (some clock)).slots w n = some d at slot
    change put (t.create b md).descriptions clock (some b.file) d = some file at desc
    rw [put,(createSlots t b md).2] at desc
    split at desc
    · cases Option.some.inj desc
      exact .inr (.inr ⟨_,_,_,_,b,hop,target,id⟩)
    · rename_i ne
      rcases bindSlot slot with old | key
      · rw [(createSlots t b md).1] at old
        exact .inl ⟨n,file,old,desc,id⟩
      · exact (ne (Option.some.inj key.symm)).elim
  · obtain ⟨n,file,slot,desc,id⟩ := hit
    exact .inl ⟨n,file,(bindSlot slot).resolve_right (by intro h; contradiction),desc,id⟩
  · rename_i md b _ _
    unfold Table.create at hit
    split at hit <;> exact .inl hit
  · rename_i src dst hop
    obtain ⟨n,file,slot,desc,id⟩ := hit
    rcases bindSlot slot with old | copied
    · exact .inl ⟨n,file,old,desc,id⟩
    · exact .inr (.inl ⟨by rw [hop]; rfl,src,file,copied,desc,id⟩)
  · obtain ⟨n,file,slot,desc,id⟩ := hit
    exact .inl ⟨n,file,(bindSlot slot).resolve_right (by intro h; contradiction),desc,id⟩
  · rename_i pid hop
    obtain ⟨n,file,slot,desc,id⟩ := hit
    simp only [put] at slot
    split at slot
    · exact .inr (.inl ⟨by rw [hop]; rfl,n,file,slot,desc,id⟩)
    · exact .inl ⟨n,file,slot,desc,id⟩
  · split at hit <;> exact .inl hit

def Activation (t : Table) (x y : FsNames) :=
  ∀ w p, y.process w = some p → x.process w = none →
    ∀ fd d, t.slots w fd = some d →
    ∃ a q n, x.process a = some q ∧ t.slots a n = some d

theorem Link.previous (rep : RepresentsFs m s x) (map : x.inode i = some u)
    {p : Fin 16} (resident : x.process w = some p)
    (link : Link s.table w d i) : Reference m x op u := by
  obtain ⟨fd,h,slot,desc,id⟩ := link
  obtain ⟨f,o,_,name,active⟩ := (rep.table.slots _ _ resident _ _).mp slot
  obtain ⟨file,v,old,ix,openAt⟩ := rep.table.opened _ _ resident _ _ _ active name
  cases Option.some.inj (old.symm.trans desc)
  rw [← id] at map
  cases Option.some.inj (ix.symm.trans map)
  exact .inherited w p f o resident active openAt.1

theorem Activation.references (act : Activation s.table x y) (rep : RepresentsFs m s x)
    (clock : Clocked s x) (cur : Current s op) (who : Issuer x op)
    (table : TableAt m' (Workspace.step s op.request).table y)
    (pages : PageLog m m' x y s.clock (Workspace.observe s op.request).edit) :
    References m m' x y op := by
  intro w p next f o file u object old
  obtain ⟨d,key⟩ := table.covered _ _ next _ _ file
  obtain ⟨h,v,desc,id,opened⟩ := table.opened _ _ next _ _ _ file key
  cases Fin.ext (opened.1.symm.trans object : v.val = u.val)
  have hit : Link (Workspace.step s op.request).table w d h.inode :=
    ⟨f.val,h,(table.slots _ _ next _ _).mpr ⟨f,o,rfl,key,file⟩,desc,rfl⟩
  have before := (pages.reused _ _ id old).1
  rcases linkSource (t := s.table) (clock := s.clock) (e := Workspace.observe s op.request) hit
      with same | ⟨ap,link⟩ | ⟨fd,path,flags,md,b,ap,target,inode⟩
  · cases found : x.process w with
    | some q => exact same.previous rep before found
    | none =>
      obtain ⟨n,a,slot,description,name⟩ := same
      obtain ⟨parent,q,k,resident,prev⟩ := act w p next found n d slot
      exact Link.previous rep before resident ⟨k,a,prev,description,name⟩
  · obtain ⟨a,issued⟩ := Option.isSome_iff_exists.mp ap
    have role := who a (Eq.trans cur issued)
    have parent : ∃ p, x.process op.request.owner = some p := by
      split at role
      · rename_i eq
        rw [eq]
        exact ⟨1,rep.table.tools⟩
      · exact ⟨_,role⟩
    obtain ⟨q,resident⟩ := parent
    exact link.previous rep before resident
  · refine .selected fd path flags md (Eq.trans cur ap) ?_
    change Workspace.resolve s op.request.owner (Workspace.action s.table op.request) = some b at target
    change Workspace.action s.table op.request = _ at ap
    rw [ap,Workspace.resolve] at target
    rw [← inode] at before
    split at target
    · rename_i hit
      cases Option.some.inj target
      exact pathSlot rep hit before
    · split at target
      · cases Option.some.inj target
        change x.inode (.created s.clock) = some _ at before
        rw [(clock _ (Nat.le_refl _)).2] at before
        contradiction
      · contradiction

end JobChannel.HTTPS.Agent.ToolsShared
