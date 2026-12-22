import Harness.Proofs.HighItemFrame
import Harness.Proofs.HighItemMoreOps
import Harness.Proofs.HighStrcmpInvoke

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {m : σ} {i j k pc : Nat} {x : Word}
  {bs xs ys : Bytes}

variable {seen : List Bytes}

variable {items : List Item}

open Transport (SafeReturn CertWalk CertCursor CertStep HighStrcmp)

variable {tab : Table} {f : Fields.Index}

variable [Separate σ] [StackModel σ]

def Tagged (s : X86.State σ) (m : σ) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) (tool : Tool) : Prop :=
  ∃ u, Calling s u m 0x3e1f tab seen items f ∧ dword u 6 = BitVec.ofNat 32 tool.tag.toNat

theorem nameCheck (exit : HighEpilogue)
    (p : Calling s t m 0x3c3a tab seen items f)
    (name : gpr t 13 = BitVec.ofNat 64 (f.get 15)) :
    match (tab.row (f.get 15)).string with
    | none => Reject s
    | some _ => ∃ u, Calling s u m 0x3c50 tab seen items f ∧ gpr u 14 = rowIndex (f.get 15) := by
  obtain ⟨b,hb,gb⟩ := step3c3a (CertCursor.start (p.site moreFound))
  obtain ⟨c,hc,gc⟩ := step3c42 hb
  have idx : gpr b 14 + gpr b 13 = rowIndex (f.get 15) := by
    rw [BitVec.add_comm,gb]
    change gpr t 13 + ((gpr t 13 <<< (2 : Nat)) + 0#64) = _
    rw [name,← BitVec.add_assoc,rowAddress]
  rw [idx] at gc
  have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have loc : gpr c 12 + (gpr c 14 <<< (2 : Nat)) + 0 = cell (f.get 15) 0 := by
    rw [pc.rows,gc]; rfl
  obtain ⟨d,hd,gd,fd⟩ := step3c45 (CertCursor.start (pc.site moreFound)) (by
    rw [loc]; exact pc.loaded.read (cell_area (p.small 15) (by decide)))
  obtain ⟨u,hu,gu⟩ := step3c4a hd
  rw [fd,loc] at hu
  have pu := pc.later hu (by rw [gu,gd]) (by rw [gu,gd]) (by rw [gu,gd]) (by rw [gu,gd]) (by rw [gu,gd])
  have str := pc.table.string _ (p.below 15)
  generalize (tab.row (f.get 15)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pu
    exact rejectProjection exit pu.toChecked pu.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pu
    exact ⟨u,pu,by rw [gu,gd,gc]; rfl⟩

omit [StackModel σ] in
theorem nameAddresses (p : Calling s t m 0x3c73 tab seen items f)
    (idx : gpr t 14 = rowIndex (f.get 15)) (eq : (tab.row (f.get 15)).string = some bs) :
    ∃ u, Calling s u m 0x3c8a tab seen items f ∧
      gpr u 13 = cell (f.get 15) 0 ∧ gpr u 14 = cell (f.get 15) 12 := by
  obtain ⟨b,hb,gb⟩ := step3c73 (CertCursor.start (p.site moreFound))
  rw [p.rows,idx] at gb
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  have loc : gpr b 13 + 0 = cell (f.get 15) 0 := by
    rw [gb,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]; rfl
  obtain ⟨c,hc,gc,fc⟩ := step3c77 (CertCursor.start (pb.site moreFound)) (by
    rw [loc]; exact pb.loaded.read (cell_area (p.small 15) (by decide)))
  obtain ⟨d,hd,gd⟩ := step3c7c hc
  rw [fc,loc,Projection.nameKind pb.forget eq,beq_self_eq_true] at hd
  obtain ⟨e,he,ge⟩ := step3c82 hd
  obtain ⟨u,hu,gu⟩ := step3c86 he
  have off : gpr e 14 + 0xc = cell (f.get 15) 12 := by
    rw [ge,gd,gc,gb]
    change gpr t 12 + (gpr t 14 <<< (2 : Nat)) + 0#64 + 0xc = _
    rw [p.rows,idx,BitVec.add_zero]; rfl
  rw [off] at gu
  exact ⟨u,pb.later hu (by rw [gu,ge,gd,gc]; rfl) (by rw [gu,ge,gd,gc]; rfl) (by rw [gu,ge,gd,gc]; rfl) (by rw [gu,ge,gd,gc]; rfl) (by rw [gu,ge,gd,gc]; rfl),by rw [gu,ge,gd,gc,gb]; rfl,by rw [gu]; rfl⟩

theorem matchListDir (cmp : HighStrcmp)
    (p : Calling s t m 0x3c50 tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs)
    (idx : gpr t 14 = rowIndex (f.get 15)) :
    if bs = literal "list_dir" then Tagged s m tab seen items f .listDir
    else ∃ u, Calling s u m 0x3c73 tab seen items f ∧
      gpr u 14 = rowIndex (f.get 15) := by
  have q := p
  obtain ⟨l,hl,field,src⟩ := (q.str eq).source
  have addr : gpr t 12 + (gpr t 14 <<< (2 : Nat)) + 0xc = cell (f.get 15) 12 := by
    rw [p.rows,idx]; rfl
  obtain ⟨b,hb,gb⟩ := step3c50 (CertCursor.start (q.site moreFound)) (by
    rw [addr]; exact q.loaded.read (cell_area (p.small 15) (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3c55 hb
  obtain ⟨d,hd,gd⟩ := step3c5c hc
  have ptr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  rw [ptr] at gd
  obtain ⟨h,hh,gh⟩ := step3c5f hd
  have ph := q.later hh (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3c66 (ph.site moreFound) ph.pushRoom
  have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,ch,same,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,gh,gd]; exact src)
    Projection.matchListDirName (by rw [gh]; rfl)
  have pr := ph.spills back ch (by decide) walk
  obtain ⟨z,hz,gz,fz⟩ := step3c6b (CertCursor.start (pr.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3c6d hz
  rw [fz] at hu
  have pu := pr.later hu (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz])
  split
  · next ok =>
    rw [same.mpr ok,beq_self_eq_true] at pu
    obtain ⟨v,hv,gv⟩ := step3dfa (CertCursor.start (pu.site moreFound))
    rw [BitVec.xor_self] at gv
    obtain ⟨a,ha,ga⟩ := step3dfc hv
    exact ⟨a,pu.later ha (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl),by rw [dword,ga,gv]; rfl⟩
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad (same.mp e))] at pu
    exact ⟨u,pu,
      by rw [gu,gz,back.saved 14 (by decide),gh,gd,gc,gb]; exact idx⟩

theorem matchReadFile (cmp : HighStrcmp)
    (p : Calling s t m 0x3c8a tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs)
    (kind : gpr t 13 = cell (f.get 15) 0) (off : gpr t 14 = cell (f.get 15) 12) :
    if bs = literal "read_file" then Tagged s m tab seen items f .readFile
    else ∃ u, Calling s u m 0x3cab tab seen items f ∧
      gpr u 13 = cell (f.get 15) 0 ∧ gpr u 14 = cell (f.get 15) 12 := by
  have q := p
  obtain ⟨l,hl,field,src⟩ := (q.str eq).source
  have addr : gpr t 14 + 0 = cell (f.get 15) 12 := by
    rw [off,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨b,hb,gb⟩ := step3c8a (CertCursor.start (q.site moreFound)) (by
    rw [addr]; exact q.loaded.read (cell_area (p.small 15) (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3c8d hb
  obtain ⟨d,hd,gd⟩ := step3c94 hc
  have ptr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  rw [ptr] at gd
  obtain ⟨h,hh,gh⟩ := step3c97 hd
  have ph := q.later hh (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3c9e (ph.site moreFound) ph.pushRoom
  have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,ch,same,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,gh,gd]; exact src)
    Projection.matchReadFileName (by rw [gh]; rfl)
  have pr := ph.spills back ch (by decide) walk
  obtain ⟨z,hz,gz,fz⟩ := step3ca3 (CertCursor.start (pr.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3ca5 hz
  rw [fz] at hu
  have pu := pr.later hu (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz])
  split
  · next ok =>
    rw [same.mpr ok,beq_self_eq_true] at pu
    obtain ⟨v,hv,gv⟩ := step3dfe (CertCursor.start (pu.site moreFound))
    obtain ⟨a,ha,ga⟩ := step3e03 hv
    exact ⟨a,pu.later ha (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl),by rw [dword,ga,gv]; rfl⟩
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad (same.mp e))] at pu
    exact ⟨u,pu,
      by rw [gu,gz,back.saved 13 (by decide),gh,gd,gc,gb]; exact kind,
      by rw [gu,gz,back.saved 14 (by decide),gh,gd,gc,gb]; exact off⟩

theorem matchWriteFile (cmp : HighStrcmp)
    (p : Calling s t m 0x3cab tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs)
    (kind : gpr t 13 = cell (f.get 15) 0) (off : gpr t 14 = cell (f.get 15) 12) :
    if bs = literal "write_file" then Tagged s m tab seen items f .writeFile
    else ∃ u, Calling s u m 0x3cd7 tab seen items f ∧
      gpr u 13 = cell (f.get 15) 0 ∧ gpr u 14 = cell (f.get 15) 12 := by
  have loc : gpr t 13 + 0 = cell (f.get 15) 0 := by
    rw [kind,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨j,hj,gj,fj⟩ := step3cab (CertCursor.start (p.site moreFound)) (by
    rw [loc]; exact p.loaded.read (cell_area (p.small 15) (by decide)))
  obtain ⟨k,hk,gk⟩ := step3cb0 hj
  rw [fj,loc,Projection.nameKind p.forget eq,beq_self_eq_true] at hk
  have q : Calling s k m 0x3cb6 tab seen items f := p.later hk (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj])
  obtain ⟨l,hl,field,src⟩ := (q.str eq).source
  have addr : gpr k 14 + 0 = cell (f.get 15) 12 := by
    rw [gk,gj,off,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨b,hb,gb⟩ := step3cb6 (CertCursor.start (q.site moreFound)) (by
    rw [addr]; exact q.loaded.read (cell_area (p.small 15) (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3cb9 hb
  obtain ⟨d,hd,gd⟩ := step3cc0 hc
  have ptr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  rw [ptr] at gd
  obtain ⟨h,hh,gh⟩ := step3cc3 hd
  have ph := q.later hh (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3cca (ph.site moreFound) ph.pushRoom
  have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,ch,same,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,gh,gd]; exact src)
    Projection.matchWriteFileName (by rw [gh]; rfl)
  have pr := ph.spills back ch (by decide) walk
  obtain ⟨z,hz,gz,fz⟩ := step3ccf (CertCursor.start (pr.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3cd1 hz
  rw [fz] at hu
  have pu := pr.later hu (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz])
  split
  · next ok =>
    rw [same.mpr ok,beq_self_eq_true] at pu
    obtain ⟨v,hv,gv⟩ := step3e05 (CertCursor.start (pu.site moreFound))
    obtain ⟨a,ha,ga⟩ := step3e0a hv
    exact ⟨a,pu.later ha (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl),by rw [dword,ga,gv]; rfl⟩
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad (same.mp e))] at pu
    exact ⟨u,pu,
      by rw [gu,gz,back.saved 13 (by decide),gh,gd,gc,gb,gk,gj]; exact kind,
      by rw [gu,gz,back.saved 14 (by decide),gh,gd,gc,gb,gk,gj]; exact off⟩

theorem matchStat (cmp : HighStrcmp)
    (p : Calling s t m 0x3cd7 tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs)
    (kind : gpr t 13 = cell (f.get 15) 0) (off : gpr t 14 = cell (f.get 15) 12) :
    if bs = literal "stat" then Tagged s m tab seen items f .stat
    else ∃ u, Calling s u m 0x3d03 tab seen items f ∧
      gpr u 13 = cell (f.get 15) 0 ∧ gpr u 14 = cell (f.get 15) 12 := by
  have loc : gpr t 13 + 0 = cell (f.get 15) 0 := by
    rw [kind,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨j,hj,gj,fj⟩ := step3cd7 (CertCursor.start (p.site moreFound)) (by
    rw [loc]; exact p.loaded.read (cell_area (p.small 15) (by decide)))
  obtain ⟨k,hk,gk⟩ := step3cdc hj
  rw [fj,loc,Projection.nameKind p.forget eq,beq_self_eq_true] at hk
  have q : Calling s k m 0x3ce2 tab seen items f := p.later hk (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj])
  obtain ⟨l,hl,field,src⟩ := (q.str eq).source
  have addr : gpr k 14 + 0 = cell (f.get 15) 12 := by
    rw [gk,gj,off,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨b,hb,gb⟩ := step3ce2 (CertCursor.start (q.site moreFound)) (by
    rw [addr]; exact q.loaded.read (cell_area (p.small 15) (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3ce5 hb
  obtain ⟨d,hd,gd⟩ := step3cec hc
  have ptr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  rw [ptr] at gd
  obtain ⟨h,hh,gh⟩ := step3cef hd
  have ph := q.later hh (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3cf6 (ph.site moreFound) ph.pushRoom
  have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,ch,same,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,gh,gd]; exact src)
    Projection.matchStatName (by rw [gh]; rfl)
  have pr := ph.spills back ch (by decide) walk
  obtain ⟨z,hz,gz,fz⟩ := step3cfb (CertCursor.start (pr.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3cfd hz
  rw [fz] at hu
  have pu := pr.later hu (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz])
  split
  · next ok =>
    rw [same.mpr ok,beq_self_eq_true] at pu
    obtain ⟨v,hv,gv⟩ := step3e0c (CertCursor.start (pu.site moreFound))
    obtain ⟨a,ha,ga⟩ := step3e11 hv
    exact ⟨a,pu.later ha (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl),by rw [dword,ga,gv]; rfl⟩
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad (same.mp e))] at pu
    exact ⟨u,pu,
      by rw [gu,gz,back.saved 13 (by decide),gh,gd,gc,gb,gk,gj]; exact kind,
      by rw [gu,gz,back.saved 14 (by decide),gh,gd,gc,gb,gk,gj]; exact off⟩

theorem matchChmod (cmp : HighStrcmp)
    (p : Calling s t m 0x3d03 tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs)
    (kind : gpr t 13 = cell (f.get 15) 0) (off : gpr t 14 = cell (f.get 15) 12) :
    if bs = literal "chmod" then Tagged s m tab seen items f .chmod
    else ∃ u, Calling s u m 0x3d2f tab seen items f ∧
      gpr u 13 = cell (f.get 15) 0 ∧ gpr u 14 = cell (f.get 15) 12 := by
  have loc : gpr t 13 + 0 = cell (f.get 15) 0 := by
    rw [kind,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨j,hj,gj,fj⟩ := step3d03 (CertCursor.start (p.site moreFound)) (by
    rw [loc]; exact p.loaded.read (cell_area (p.small 15) (by decide)))
  obtain ⟨k,hk,gk⟩ := step3d08 hj
  rw [fj,loc,Projection.nameKind p.forget eq,beq_self_eq_true] at hk
  have q : Calling s k m 0x3d0e tab seen items f := p.later hk (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj])
  obtain ⟨l,hl,field,src⟩ := (q.str eq).source
  have addr : gpr k 14 + 0 = cell (f.get 15) 12 := by
    rw [gk,gj,off,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨b,hb,gb⟩ := step3d0e (CertCursor.start (q.site moreFound)) (by
    rw [addr]; exact q.loaded.read (cell_area (p.small 15) (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3d11 hb
  obtain ⟨d,hd,gd⟩ := step3d18 hc
  have ptr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  rw [ptr] at gd
  obtain ⟨h,hh,gh⟩ := step3d1b hd
  have ph := q.later hh (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3d22 (ph.site moreFound) ph.pushRoom
  have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,ch,same,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,gh,gd]; exact src)
    Projection.matchChmodName (by rw [gh]; rfl)
  have pr := ph.spills back ch (by decide) walk
  obtain ⟨z,hz,gz,fz⟩ := step3d27 (CertCursor.start (pr.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3d29 hz
  rw [fz] at hu
  have pu := pr.later hu (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz])
  split
  · next ok =>
    rw [same.mpr ok,beq_self_eq_true] at pu
    obtain ⟨v,hv,gv⟩ := step3e13 (CertCursor.start (pu.site moreFound))
    obtain ⟨a,ha,ga⟩ := step3e18 hv
    exact ⟨a,pu.later ha (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl) (by rw [ga,gv]; rfl),by rw [dword,ga,gv]; rfl⟩
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad (same.mp e))] at pu
    exact ⟨u,pu,
      by rw [gu,gz,back.saved 13 (by decide),gh,gd,gc,gb,gk,gj]; exact kind,
      by rw [gu,gz,back.saved 14 (by decide),gh,gd,gc,gb,gk,gj]; exact off⟩

theorem matchRename (cmp : HighStrcmp)
    (p : Calling s t m 0x3d2f tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs)
    (kind : gpr t 13 = cell (f.get 15) 0) (off : gpr t 14 = cell (f.get 15) 12) :
    if bs = literal "rename" then Tagged s m tab seen items f .rename
    else ∃ u, Calling s u m 0x3d5b tab seen items f ∧
      gpr u 13 = cell (f.get 15) 0 ∧ gpr u 14 = cell (f.get 15) 12 := by
  have loc : gpr t 13 + 0 = cell (f.get 15) 0 := by
    rw [kind,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨j,hj,gj,fj⟩ := step3d2f (CertCursor.start (p.site moreFound)) (by
    rw [loc]; exact p.loaded.read (cell_area (p.small 15) (by decide)))
  obtain ⟨k,hk,gk⟩ := step3d34 hj
  rw [fj,loc,Projection.nameKind p.forget eq,beq_self_eq_true] at hk
  have q : Calling s k m 0x3d3a tab seen items f := p.later hk (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj])
  obtain ⟨l,hl,field,src⟩ := (q.str eq).source
  have addr : gpr k 14 + 0 = cell (f.get 15) 12 := by
    rw [gk,gj,off,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨b,hb,gb⟩ := step3d3a (CertCursor.start (q.site moreFound)) (by
    rw [addr]; exact q.loaded.read (cell_area (p.small 15) (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3d3d hb
  obtain ⟨d,hd,gd⟩ := step3d44 hc
  have ptr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  rw [ptr] at gd
  obtain ⟨h,hh,gh⟩ := step3d47 hd
  have ph := q.later hh (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3d4e (ph.site moreFound) ph.pushRoom
  have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,ch,same,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,gh,gd]; exact src)
    Projection.matchRenameName (by rw [gh]; rfl)
  have pr := ph.spills back ch (by decide) walk
  obtain ⟨z,hz,gz,fz⟩ := step3d53 (CertCursor.start (pr.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3d55 hz
  rw [fz] at hu
  have pu := pr.later hu (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz]) (by rw [gu,gz])
  split
  · next ok =>
    rw [same.mpr ok,beq_self_eq_true] at pu
    obtain ⟨v,hv,gv⟩ := step3e1a (CertCursor.start (pu.site moreFound))
    exact ⟨v,pu.later hv (by rw [gv]; rfl) (by rw [gv]; rfl) (by rw [gv]; rfl) (by rw [gv]; rfl) (by rw [gv]; rfl),by rw [dword,gv]; rfl⟩
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad (same.mp e))] at pu
    exact ⟨u,pu,
      by rw [gu,gz,back.saved 13 (by decide),gh,gd,gc,gb,gk,gj]; exact kind,
      by rw [gu,gz,back.saved 14 (by decide),gh,gd,gc,gb,gk,gj]; exact off⟩

theorem matchRun (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Calling s t m 0x3d5b tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs)
    (kind : gpr t 13 = cell (f.get 15) 0) (off : gpr t 14 = cell (f.get 15) 12) :
    if bs = literal "run" then Tagged s m tab seen items f .run
    else Reject s := by
  have loc : gpr t 13 + 0 = cell (f.get 15) 0 := by
    rw [kind,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨j,hj,gj,fj⟩ := step3d5b (CertCursor.start (p.site moreFound)) (by
    rw [loc]; exact p.loaded.read (cell_area (p.small 15) (by decide)))
  obtain ⟨k,hk,gk⟩ := step3d60 hj
  rw [fj,loc,Projection.nameKind p.forget eq,beq_self_eq_true] at hk
  have q : Calling s k m 0x3d66 tab seen items f := p.later hk (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj]) (by rw [gk,gj])
  obtain ⟨l,hl,field,src⟩ := (q.str eq).source
  have addr : gpr k 14 + 0 = cell (f.get 15) 12 := by
    rw [gk,gj,off,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨b,hb,gb⟩ := step3d66 (CertCursor.start (q.site moreFound)) (by
    rw [addr]; exact q.loaded.read (cell_area (p.small 15) (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3d69 hb
  obtain ⟨d,hd,gd⟩ := step3d70 hc
  have ptr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  rw [ptr] at gd
  obtain ⟨h,hh,gh⟩ := step3d73 hd
  have ph := q.later hh (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl) (by rw [gh,gd,gc,gb]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3d7a (ph.site moreFound) ph.pushRoom
  have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,ch,same,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,gh,gd]; exact src)
    Projection.matchRunName (by rw [gh]; rfl)
  have pr := ph.spills back ch (by decide) walk
  obtain ⟨y,hy,gy⟩ := step3d7f (CertCursor.start (pr.site moreFound))
  obtain ⟨z,hz,gz,fz⟩ := step3d84 hy
  have keep : dword y 0 = dword r 0 := by rw [dword,gy]; rfl
  obtain ⟨u,hu,gu⟩ := step3d86 hz
  rw [fz,keep] at hu
  have pu := pr.later hu (by rw [gu,gz,gy]; rfl) (by rw [gu,gz,gy]; rfl) (by rw [gu,gz,gy]; rfl) (by rw [gu,gz,gy]; rfl) (by rw [gu,gz,gy]; rfl)
  split
  · next ok =>
    rw [same.mpr ok,beq_self_eq_true] at pu
    exact ⟨u,pu,by rw [dword,gu,gz,gy]; rfl⟩
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad (same.mp e))] at pu
    obtain ⟨v,hv,gv⟩ := step3d8c (CertCursor.start (pu.site moreFound))
    have pv := pu.later hv (by rw [gv]) (by rw [gv]) (by rw [gv]) (by rw [gv]) (by rw [gv])
    exact rejectProjection exit pv.toChecked pv.zero

theorem lookupName (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Calling s t m 0x3c50 tab seen items f)
    (eq : (tab.row (f.get 15)).string = some bs) (idx : gpr t 14 = rowIndex (f.get 15)) :
    match Provider.byName bs with
    | none => Reject s
    | some tool => Tagged s m tab seen items f tool := by
  simp only [Provider.byName,Provider.tools,List.find?_cons,List.find?_nil,Tool.name]
  have case0 := matchListDir cmp p eq idx
  by_cases h0 : bs = literal "list_dir"
  · rw [ite_eq_left h0] at case0
    rw [beq_iff_eq.mpr h0.symm]
    exact case0
  rw [ite_eq_right h0] at case0
  rw [beq_eq_false_iff_ne.mpr (Ne.symm h0)]
  obtain ⟨w,q,offset⟩ := case0
  obtain ⟨_,p1,loc1,off1⟩ := nameAddresses q offset eq
  have case1 := matchReadFile cmp p1 eq loc1 off1
  by_cases h1 : bs = literal "read_file"
  · rw [ite_eq_left h1] at case1
    rw [beq_iff_eq.mpr h1.symm]
    exact case1
  rw [ite_eq_right h1] at case1
  rw [beq_eq_false_iff_ne.mpr (Ne.symm h1)]
  obtain ⟨_,p2,loc2,off2⟩ := case1
  have case2 := matchWriteFile cmp p2 eq loc2 off2
  by_cases h2 : bs = literal "write_file"
  · rw [ite_eq_left h2] at case2
    rw [beq_iff_eq.mpr h2.symm]
    exact case2
  rw [ite_eq_right h2] at case2
  rw [beq_eq_false_iff_ne.mpr (Ne.symm h2)]
  obtain ⟨_,p3,loc3,off3⟩ := case2
  have case3 := matchStat cmp p3 eq loc3 off3
  by_cases h3 : bs = literal "stat"
  · rw [ite_eq_left h3] at case3
    rw [beq_iff_eq.mpr h3.symm]
    exact case3
  rw [ite_eq_right h3] at case3
  rw [beq_eq_false_iff_ne.mpr (Ne.symm h3)]
  obtain ⟨_,p4,loc4,off4⟩ := case3
  have case4 := matchChmod cmp p4 eq loc4 off4
  by_cases h4 : bs = literal "chmod"
  · rw [ite_eq_left h4] at case4
    rw [beq_iff_eq.mpr h4.symm]
    exact case4
  rw [ite_eq_right h4] at case4
  rw [beq_eq_false_iff_ne.mpr (Ne.symm h4)]
  obtain ⟨_,p5,loc5,off5⟩ := case4
  have case5 := matchRename cmp p5 eq loc5 off5
  by_cases h5 : bs = literal "rename"
  · rw [ite_eq_left h5] at case5
    rw [beq_iff_eq.mpr h5.symm]
    exact case5
  rw [ite_eq_right h5] at case5
  rw [beq_eq_false_iff_ne.mpr (Ne.symm h5)]
  obtain ⟨_,p6,loc6,off6⟩ := case5
  have case6 := matchRun exit cmp p6 eq loc6 off6
  by_cases h6 : bs = literal "run"
  · rw [ite_eq_left h6] at case6
    rw [beq_iff_eq.mpr h6.symm]
    exact case6
  rw [ite_eq_right h6] at case6
  rw [beq_eq_false_iff_ne.mpr (Ne.symm h6)]
  exact case6

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
