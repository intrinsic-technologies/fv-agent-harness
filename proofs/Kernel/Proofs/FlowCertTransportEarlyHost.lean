import Kernel.Proofs.FlowCertTransportEarlyPath
import Kernel.Proofs.NicExecHostStart

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin NicAdmin.Attr
open FlowCert (DmaBacked HostEntry Reset EarlySpan)
open PortCodec (AtResetPC AtHost hostFrame)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.enter
kept_path FlowCert.hostPath

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d model : PlatformState} {l i j k : Nat}

theorem pcHistory {P : Check} {n : Nat} {R : Resume.Post}
    (plan : Resume.PlanCost e sig (Kept P) n i a R) :
    Resume.PlanCost e sig (Kept P) n i a
      (fun j c => Span e sig (PC.protect P) i a j c ∧ i+n ≤ j ∧ R j c) :=
  plan.history.weaken fun out => ⟨out.1.map (fun _ _ _ _ _ step => step.logged),out.2⟩

variable [Kernel.Proofs.NetworkConfig]

theorem attrPrologue (he : EnvValid c6iMetalLayout e) (cur : RunMac.Cursor w e sig model i b)
    (init : NicExec.AdminStart w e sig l a i b) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 10 i b
      (Entered w e sig model b) := by
  obtain ⟨_,_,_,_,hist⟩ := init.history
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.enter (x := view b)
    init.pc hist.entry.sp hist.entry.rdi hist.entry.rsi
  apply (pcHistory (guarded (i := i) (sig := sig) he init.ready.toReady cert.direction)).weaken
  rintro j c ⟨path,_,str,live,y,out,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ q => q.1.1
  obtain ⟨cold,cfg,mem⟩ := NicExec.resetThrough quiet init.device
  have silent := (ResetPhase.quiet_span (r := .released) init.device.dev init.ready.dma quiet).2.2.2
  have cursor := cur.through live.cpu.world (path.map fun _ _ _ _ _ q => .quiet q.1) silent
  rw [out.ram] at fr
  have stable : Frame (NicAdmin.Attr.Outside w) b.cpu.external c.cpu.external :=
    ((NicAdmin.Attr.frame (view b)).mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have ready := ready_quiet init.ready live quiet (stable.mono fun _ => NicAdmin.Attr.Outside.tables live.cpu.world)
  have regs : c.cpu.GPR = y.regs := mt.regs
  refine ⟨cursor,ready,cold,?_,?_,?_,str,stable,mt.pc.trans out.pc,?_,?_,?_,?_,?_,?_,⟨_,quiet⟩⟩
  · rw [cfg]
    exact init.admin.frame (mem.mono fun _ hp => .inr hp.1)
  · intro p hp
    have dma : b.nic.cfg.dma.contains p := by
      rw [init.ready.dma]
      change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
      unfold Window at hp
      omega
    exact (mem p (.inl dma)).trans (init.pages p hp)
  · apply (NicAdmin.Attr.saved (x := view b) hist.entry.ret.read).frame
    refine fr.mono fun _ hp => Inputs.stable live.cpu.world (.inl (.inr (.inl ?_)))
    unfold Window at hp
    omega
  · rw [regs,out.sp]
  · rw [regs,out.bp]
  · rw [regs,out.bx]
  · rw [regs,out.cmd]
  · rw [regs,out.base]
  · rw [regs]; exact out.keep

theorem configureAenq (h : Entered w e sig model b k d) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) 3 k d
      (Configured w e sig model b) := by
  have reg : (view d).reg 12 = 0xb2d05e00 := h.base
  have p := h.cursor.beginConfig h.ready (.reset h.cold) h.pc
  have p := RunMac.write he p NicBar.ip2098be reg (by unfold NicBar.ConfigWord; decide)
  have p := RunMac.write he p NicBar.ip2098ca reg (by unfold NicBar.ConfigWord; decide)
  have p := RunMac.write he p NicBar.ip2098d6 reg (by unfold NicBar.ConfigWord; decide)
  apply (pcHistory (Bar.protectCost p h.ready.cpu.world h.ready.cpu.free
    (fun eq => NicBar.ip2098be.notExec (h.pc.symm.trans eq))
    (fun eq => Bar.firstNotRx NicBar.ip2098be (h.pc.symm.trans eq)))).weaken
  rintro j c ⟨path,_,cur,post⟩
  have fr : Frame (Service.Shadow.Rest c.nic.cfg) (NicBar.programAenq d.cpu.external) c.cpu.external :=
    NicBar.restFrame _ post.frame
  have idle : c.nic.dev = DmaCold.device := by rw [post.nic]; exact h.cold.dev
  have str := StringStep.through path (fun _ _ _ _ q => .bar q.1)
  refine ⟨cur,post.ready,⟨idle,?_⟩,NicBar.AdminRegs.frame ?_ fr,
    (NicBar.aenq_regs post.ready.dma _).frame fr,h.strings.trans str,post.pc,
    ?_,?_,?_,?_,k,d,h,path.map (fun _ _ _ _ _ q => q.1),post⟩
  · rw [idle]
    exact DmaCold.armed_iff.mpr post.standby.armed
  · rw [post.nic]
    exact h.admin.programAenq
  · rw [post.regs,h.sp]
  · rw [post.regs,h.bp]
  · rw [post.regs,h.bx]
  · rw [post.regs,h.cmd]

theorem setupAenq (he : EnvValid c6iMetalLayout e) (cur : RunMac.Cursor w e sig model i b)
    (init : NicExec.AdminStart w e sig l a i b) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 13 i b
      (Configured w e sig model b) := by
  refine ((attrPrologue he cur init).map (Q := Kept (ReadCheck w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inl q.logged.1))).bind (m := 3) ?_
  intro k d post
  exact (configureAenq post he).map fun _ _ _ _ _ q => q.relabel (.inr (.inr (.inr q.logged.1)))

theorem hostSetupStringKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cold : DmaCold.Ready b) (back : DmaBacked b.cpu.external)
    (pc : b.cpu.RIP = 0x2098e2) (sp : b.cpu.GPR[4] = 0x123fd60)
    (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (Kept (FlowCert.Guarded w e sig)) 208 i b (fun _ c => StringStep b c ∧ HostEntry w e b c) := by
  have init : Reset b b := ⟨cold,rfl,rfl⟩
  apply (flow (sig := sig) (i := i) (FlowCert.reset w b) he h init back
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.hostPath (x := view b) h.cpu.code pc sp bp).direction).weaken
  rintro _ c ⟨step,live,next,back',y,done,hc,kept⟩
  have result : Reset b c := next
  have regs : c.cpu.GPR = y.regs := hc.regs
  refine ⟨step,live,result.ready,back',result.nic,result.cursor,hc.pc.trans done.pc,
    by rw [regs]; exact done.sp,by rw [regs]; exact done.bp,
    by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    by rw [regs]; exact done.dx,by rw [regs]; exact done.cx,
    by rw [regs]; exact done.regs,?_,?_,?_,?_⟩
  · apply done.cmd.frame hc.mem (by decide)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · apply done.ret.frame hc.mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact done.host.frame (kept.mono fun _ hp => FlowCert.AdminInput.scratch (.inr (.inr hp)))
  · exact fun p hp => (kept p hp.1).trans (done.frame p hp.2)

theorem hostStringEarlyKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cold : DmaCold.Ready b) (pc : b.cpu.RIP = 0x2098e2)
    (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (Kept (FlowCert.Guarded w e sig)) 208 i b (fun j c =>
      StringStep b c ∧ HostEntry w e b c ∧ NicBar.Ready w e c ∧ EarlySpan w e sig i b j c) := by
  have plan := hostSetupStringKept (i := i) (sig := sig) he h.toReady cold h.dmaBacked pc sp bp
  apply (pcHistory plan).weaken
  rintro j c ⟨path,_,fields,entry⟩
  have idle : FlowCert.AdminIdle b.nic.dev := by rw [cold.dev]; exact FlowCert.AdminIdle.reset
  exact ⟨fields,entry,entry.barReady h (path.map fun _ _ _ _ _ g => g.1),
    idle.record h.precise path⟩

theorem hostCursorKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cold : DmaCold.Ready b) (pc : b.cpu.RIP = 0x2098e2)
    (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (cur : RunMac.Cursor w e sig a i b) :
    Resume.PlanCost e sig (Kept (FlowCert.Guarded w e sig)) 208 i b (fun j c =>
      RunMac.Cursor w e sig a j c ∧ StringStep b c ∧ HostEntry w e b c ∧
      NicBar.Ready w e c ∧ EarlySpan w e sig i b j c ∧ Span e sig NicAdmin.Silent i b j c) := by
  apply (hostStringEarlyKept (i := i) (sig := sig) he h cold pc sp bp).weaken
  rintro j c ⟨fields,entry,ready,early⟩
  have path : Span e sig (FlowCert.Guarded w e sig) i b j c := early.path.map fun _ _ _ _ _ q => q.1
  have silent := NicExec.pagesSilent path cold
  have issued := NicExec.flowIssued path ready.cpu.core.priv
  exact ⟨cur.through h.cpu.world issued silent,fields,entry,ready,early,silent⟩

theorem hostPlanKept (he : EnvValid c6iMetalLayout e) (cur : RunMac.Cursor w e sig model i b)
    (init : NicExec.AdminStart w e sig l a i b) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 221 i b (HostCall w e sig model b) := by
  refine (setupAenq he cur init).bind (m := 208) ?_
  intro k d cfg
  have plan := hostCursorKept he cfg.ready cfg.cold cfg.pc cfg.sp cfg.bp cfg.cursor
  apply (plan.map (Q := Kept (ReadCheck w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inr (.inl q.logged.1)))).weaken
  rintro j c ⟨next,fields,entry,ready,early,silent⟩
  obtain ⟨admin,events⟩ := early.registers cfg.admin cfg.events
  exact ⟨next,ready,entry.ready,admin,events,cfg.hostSaved entry,cfg.strings.trans fields,
    cfg.hostPages entry,k,d,cfg,entry,early,silent⟩

theorem atHostKept (entry : AtResetPC w e sig model i b)
    (hb : Booted pin w e model) (pc : b.cpu.RIP = 0x2098a0) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 221 i b
      (AtHost w e sig model i b) := by
  have original := entry
  obtain ⟨⟨p,l,a,_,_,ret,_,post,_⟩,ramfs,files,_,cur,prior,strings,_⟩ := entry
  rcases post.exit with ⟨branch,_⟩ | ⟨_,_,_,_,_,report⟩
  · obtain ⟨k,lo,hi,state⟩ := branch.state
    rcases branch.exit with ⟨_,_,_,_,_,_,_,_,init⟩ | ⟨_,_,fail⟩
    · apply (pcHistory (hostPlanKept hb.2.1 cur init)).weaken
      rintro j c ⟨path,elapsed,call⟩
      have fr := hostFrame call
      have next := state.report.read (path.map fun _ _ _ _ _ q => q.1) call.ready fr
      exact ⟨original,path,elapsed,call,
        ⟨p,l,a,k,ret,lo,hi,call.ready,next,call.cursor,call.words state.words⟩,
        ramfs.nic hb.1 fr,files.nic hb.1 fr,prior.through cur.state cur.covers path,
        call.strings.ready strings⟩
    · exact absurd (pc.symm.trans fail) (by decide)
  · exact absurd (pc.symm.trans report.pc) (by decide)

end Kernel.Proofs.Direct.NetRun.Early
