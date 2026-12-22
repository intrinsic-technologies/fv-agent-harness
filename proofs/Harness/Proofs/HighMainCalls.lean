import Harness.Proofs.HighMainCallsSpec
import Harness.Proofs.LibTablesGeneric
import Harness.Proofs.ProcessTransportColdGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open ToolsArgs (Instruction)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

section

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  [DataModel σ] [StackModel σ] [Separate σ]
  {s x : X86.State σ} {i j n : Nat}

private theorem invoke (p : Saved s i (n+1) []) (path : CertPath s x j)
    (sp : gpr x 4 = gpr s 4) (dest ret : Nat) (disp : BitVec 32)
    (op : Instruction σ) (pin : Slice ServiceElf.image op.off op.raw)
    (off : op.off = j := by rfl)
    (raw : op.raw = encodeCallRel32 disp := by rfl)
    (pre : op.pre = DataPushPre (pcAt j) := by rfl)
    (target : branchTarget (pcAt j) 5 (disp.signExtend 64) = pcAt dest := by rfl)
    (addr : pcAt j + 5 = pcAt ret := by rfl)
    (limit : (pcAt dest).toNat < 0x100100000 := by decide)
    (lo : j < 0x4c6e := by decide)
    (safe : SafeEdge j (pcAt dest) := by decide)
    (site : SiteAt j op.raw.length x op.pre := by transport_site) :
    ∃ t, CertStep x t ∧ Code.Invoke s t dest ret n ∧ Keep x t [4] := by
  have frame : Saved x j (n+1) [] :=
    ⟨path.mapped,p.wide,path.ready,path.ip,p.bank.same sp path.mem⟩
  obtain ⟨t,call⟩ := path.toAt.call frame.bank.room dest ret disp
    (by rw [←off,←raw]; exact pin) target addr limit
  have edge := CertStep.ofStep path.toAt op (by rw [pre]; exact ⟨path.ip,frame.bank.room⟩)
    pin lo (by rw [call.rip]; exact safe) call.step off site
  exact ⟨t,edge,Code.invoked p path.forget sp call,call.keep⟩

private theorem startClock (p : Saved s 0x49b8 6 []) :
    ∃ x t a, CertPath s x 0x49bb ∧ Saved x 0x49bb 6 [] ∧
      gpr x = setReg (gpr s) 15 ((dword s 0).setWidth 64) ∧ CertClockCall x t a 0x49c0 := by
  have h := savedAt p
  obtain ⟨x,path,regs⟩ := (CertPath.start h).edit (op := op49b8 h.wide) 0x49bb 15
    ((dword s 0).setWidth 64) (pinned49b8 h.wide) h.ip rfl rfl
  have sp : gpr x 4 = gpr s 4 := by rw [regs]; rfl
  have frame : Saved x 0x49bb 6 [] :=
    ⟨path.mapped,p.wide,path.ready,path.ip,p.bank.same sp path.mem⟩
  obtain ⟨t,call⟩ := path.toAt.call frame.bank.room 0x164 0x49c0 0xffffb7a4
    (pinned49bb p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep path.toAt (op49bb p.wide) ⟨path.ip,frame.bank.room⟩
    (pinned49bb p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,clock⟩ := certClockCall (n := 0) frame call edge
  exact ⟨x,t,a,path,frame,regs,clock⟩

private theorem turnClock (p : Saved s 0x4a90 6 []) :
    ∃ t a, CertClockCall s t a 0x4a95 := by
  have h := savedAt p
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0x4a95 0xffffb6cf
    (pinned4a90 p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep h (op4a90 p.wide) ⟨h.ip,p.bank.room⟩
    (pinned4a90 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact ⟨t,certClockCall (n := 0) p call edge⟩

omit [DataModel σ] [StackModel σ] [Separate σ] in
private theorem pageEdit (h : At s i) (next : Nat) (d : Reg) (v : Word)
    (op : Instruction σ) (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, CertStep s t ∧ CertPath s t next ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,step,ready,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  have edge := CertStep.ofStep h op pre pin lo (by rw [e.rip,dst]; exact safe) step off site
  rw [put] at m
  refine ⟨t,edge,(CertPath.start h).next edge ready (e.rip.trans dst) m,written ?_ ?_⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

private theorem consumeCall (p : Saved s 0x49a2 (n+1) []) :
    ∃ t, BeforePage s t ∧ PageStores s t ∧ Code.Invoke s t 0x18e5 0x49b8 n ∧
      gpr t 7 = Code.access ∧
      gpr t 6 = 0x103ef0000 ∧
      Keep s t [4,7,6] := by
  have h := savedAt p
  obtain ⟨s1,e1,p1,g1⟩ := pageEdit h 0x49a9 7 Code.access
    (op49a2 h.wide) (pinned49a2 h.wide) h.ip rfl rfl
  obtain ⟨s2,e2,p2,g2⟩ := pageEdit p1.toAt 0x49b3 6 0x103ef0000
    (op49a9 h.wide) (pinned49a9 h.wide) p1.ip rfl rfl
  have sp : gpr s2 4 = gpr s 4 := by rw [g2,g1]; rfl
  obtain ⟨t,e3,called,keep⟩ := invoke p (p1.join p2) sp 0x18e5 0x49b8 0xffffcf2d
    (op49b3 h.wide) (pinned49b3 h.wide)
  have launch : BeforePage s t :=
    BeforePage.join (BeforePage.ofStep e1 (by rw [h.ip]; decide))
      (BeforePage.join (BeforePage.ofStep e2 (by rw [p1.ip]; decide))
        (BeforePage.ofStep e3 (by rw [p2.ip]; decide)))
  have delta : Binary.Change s2 t (stackPtr t).toNat (stackPtr s).toNat :=
    Binary.Change.then (.still (p1.join p2).mem.symm) called.delta
  have store := LibFoot.GuestStore.above delta
    (Nat.le_trans (by decide : 0x100160390 ≤ floor) called.frame.bank.free.low)
  have stores : PageStores s t :=
    .cons e1 (.still p1.mem) (.cons e2 (.still p2.mem) (.one e3 store))
  refine ⟨t,launch,stores,called,?_,?_,?_⟩
  · rw [keep 7 (by decide),g2,g1]; rfl
  · rw [keep 6 (by decide),g2,g1]; rfl
  · intro i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    obtain ⟨h4,h7,h6⟩ := ne
    rw [keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact h4),g2,g1]
    simp only [setReg,ite_eq_right h7,ite_eq_right h6]

theorem checkPrepared (p : Saved s 0x4ab5 (n+1) [])
    (path : CertPath s x 0x4abb)
    (g : gpr x = setReg (setReg (gpr s) 7 (gpr s 15)) 6 ((dword s 12).setWidth 64)) :
    ∃ t, CertStep x t ∧ Code.Invoke s t 0x23aa 0x4ac0 n ∧
      gpr t 7 = (gpr s 15) ∧
      gpr t 6 = ((dword s 12).setWidth 64) ∧
      Keep s t [4,7,6] := by
  have sp : gpr x 4 = gpr s 4 := by rw [g]; rfl
  obtain ⟨t,w,called,keep⟩ := invoke p path sp 0x23aa 0x4ac0 0xffffd8ea
    (op4abb p.wide) (pinned4abb p.wide)
  refine ⟨t,w,called,?_,?_,?_⟩
  · rw [keep 7 (by decide),g]; rfl
  · rw [keep 6 (by decide),g]; rfl
  · intro i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    obtain ⟨h4,h7,h6⟩ := ne
    rw [keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact h4),g]
    simp only [setReg,ite_eq_right h7,ite_eq_right h6]

theorem postPrepared (p : Saved s 0x4ad1 (n+1) [])
    (path : CertPath s x 0x4ae8)
    (g : gpr x = setReg (setReg (setReg (setReg (setReg (gpr s) 7 Code.access)
      6 (gpr s 0)) 2 ((dword s 12).setWidth 64)) 3 0x100fe7db0) 1 0x100fe7db0) :
    ∃ t, CertStep x t ∧ Code.Invoke s t 0x1a82 0x4aed n ∧
      gpr t 7 = Code.access ∧
      gpr t 6 = (gpr s 0) ∧
      gpr t 2 = ((dword s 12).setWidth 64) ∧
      gpr t 3 = 0x100fe7db0 ∧
      gpr t 1 = 0x100fe7db0 ∧
      Keep s t [4,7,6,2,3,1] := by
  have sp : gpr x 4 = gpr s 4 := by rw [g]; rfl
  obtain ⟨t,w,called,keep⟩ := invoke p path sp 0x1a82 0x4aed 0xffffcf95
    (op4ae8 p.wide) (pinned4ae8 p.wide)
  refine ⟨t,w,called,?_,?_,?_,?_,?_,?_⟩
  · rw [keep 7 (by decide),g]; rfl
  · rw [keep 6 (by decide),g]; rfl
  · rw [keep 2 (by decide),g]; rfl
  · rw [keep 3 (by decide),g]; rfl
  · rw [keep 1 (by decide),g]; rfl
  · intro i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    obtain ⟨h4,h7,h6,h2,h3,h1⟩ := ne
    rw [keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact h4),g]
    simp only [setReg,ite_eq_right h7,ite_eq_right h6,ite_eq_right h2,ite_eq_right h3,ite_eq_right h1]

theorem deliverPrepared (p : Saved s 0x4af5 (n+1) [])
    (path : CertPath s x 0x4afa)
    (g : gpr x = setReg (setReg (gpr s) 7 (gpr s 3)) 6 ((dword s 0).setWidth 64)) :
    ∃ t, CertStep x t ∧ Code.Invoke s t 0x2bc7 0x4aff n ∧
      gpr t 7 = (gpr s 3) ∧
      gpr t 6 = ((dword s 0).setWidth 64) ∧
      Keep s t [4,7,6] := by
  have sp : gpr x 4 = gpr s 4 := by rw [g]; rfl
  obtain ⟨t,w,called,keep⟩ := invoke p path sp 0x2bc7 0x4aff 0xffffe0c8
    (op4afa p.wide) (pinned4afa p.wide)
  refine ⟨t,w,called,?_,?_,?_⟩
  · rw [keep 7 (by decide),g]; rfl
  · rw [keep 6 (by decide),g]; rfl
  · intro i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    obtain ⟨h4,h7,h6⟩ := ne
    rw [keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact h4),g]
    simp only [setReg,ite_eq_right h7,ite_eq_right h6]

private theorem checkCall (p : Saved s 0x4ab5 (n+1) []) :
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x23aa 0x4ac0 n ∧
      gpr t 7 = (gpr s 15) ∧
      gpr t 6 = ((dword s 12).setWidth 64) ∧
      Keep s t [4,7,6] := by
  have h := savedAt p
  obtain ⟨s1,p1,g1⟩ := (CertPath.start h).edit (op := op4ab5 h.wide) 0x4ab8 7
    (gpr s 15) (pinned4ab5 h.wide) h.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4ab8 h.wide) 0x4abb 6
    ((dword s1 12).setWidth 64) (pinned4ab8 h.wide) p1.ip rfl rfl
  obtain ⟨t,edge,rest⟩ := checkPrepared p p2 (by simp only [dword,g2,g1]; rfl)
  exact ⟨t,p2.walk.join (.one edge),rest⟩

private theorem postCall (p : Saved s 0x4ad1 (n+1) []) :
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x1a82 0x4aed n ∧
      gpr t 7 = Code.access ∧
      gpr t 6 = (gpr s 0) ∧
      gpr t 2 = ((dword s 12).setWidth 64) ∧
      gpr t 3 = 0x100fe7db0 ∧
      gpr t 1 = 0x100fe7db0 ∧
      Keep s t [4,7,6,2,3,1] := by
  have h := savedAt p
  obtain ⟨s1,p1,g1⟩ := (CertPath.start h).edit (op := op4ad1 h.wide) 0x4ad8 7
    Code.access (pinned4ad1 h.wide) h.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4ad8 h.wide) 0x4adb 6
    (gpr s1 0) (pinned4ad8 h.wide) p1.ip rfl rfl
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op4adb h.wide) 0x4ade 2
    ((dword s2 12).setWidth 64) (pinned4adb h.wide) p2.ip rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op4ade h.wide) 0x4ae5 3
    0x100fe7db0 (pinned4ade h.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op4ae5 h.wide) 0x4ae8 1
    (gpr s4 3) (pinned4ae5 h.wide) p4.ip rfl rfl
  obtain ⟨t,edge,rest⟩ := postPrepared p p5 (by simp only [dword,g5,g4,g3,g2,g1]; rfl)
  exact ⟨t,p5.walk.join (.one edge),rest⟩

private theorem deliverCall (p : Saved s 0x4af5 (n+1) []) :
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x2bc7 0x4aff n ∧
      gpr t 7 = (gpr s 3) ∧
      gpr t 6 = ((dword s 0).setWidth 64) ∧
      Keep s t [4,7,6] := by
  have h := savedAt p
  obtain ⟨s1,p1,g1⟩ := (CertPath.start h).edit (op := op4af5 h.wide) 0x4af8 7
    (gpr s 3) (pinned4af5 h.wide) h.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4af8 h.wide) 0x4afa 6
    ((dword s1 0).setWidth 64) (pinned4af8 h.wide) p1.ip rfl rfl
  obtain ⟨t,edge,rest⟩ := deliverPrepared p p2 (by simp only [dword,g2,g1]; rfl)
  exact ⟨t,p2.walk.join (.one edge),rest⟩

theorem finishedStep (p : Saved s 0x4b9d (n+1) []) :
    ∃ t, CertStep s t ∧ Code.Invoke s t 0x2f48 0x4ba2 n ∧ Keep s t [4] :=
  invoke p (CertPath.start (savedAt p)) rfl 0x2f48 0x4ba2 0xffffe3a6
    (op4b9d p.wide) (pinned4b9d p.wide)

theorem invalidStep (p : Saved s 0x4bfd (n+1) []) :
    ∃ t, CertStep s t ∧ Code.Invoke s t 0x4c0f 0x4c02 n ∧ Keep s t [4] :=
  invoke p (CertPath.start (savedAt p)) rfl 0x4c0f 0x4c02 0xd
    (op4bfd p.wide) (pinned4bfd p.wide)

end

theorem rejectStep : RejectStep := by
  intro s n p
  exact invoke p (CertPath.start (savedAt p)) rfl 0x4c0f 0x4bfb 0x14
    (op4bf6 p.wide) (pinned4bf6 p.wide)

theorem calls : Calls where
  consumeCall := consumeCall
  initialClockCall := startClock
  requestClockCall := turnClock
  checkCall := checkCall
  postCall := postCall
  deliverCall := deliverCall
  finishedCall p := by
    obtain ⟨t,step,rest⟩ := finishedStep p
    exact ⟨t,.one step,rest⟩
  rejectCall p := by
    obtain ⟨t,step,rest⟩ := rejectStep p
    exact ⟨t,.one step,rest⟩
  invalidCall p := by
    obtain ⟨t,step,rest⟩ := invalidStep p
    exact ⟨t,.one step,rest⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
