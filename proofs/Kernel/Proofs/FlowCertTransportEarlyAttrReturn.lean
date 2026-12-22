import Kernel.Proofs.FlowCertTransportEarlySubmitPoll
import Kernel.Proofs.NicExecAttrFailed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.AttrReturn
open NicExec.Queue (Advance)
open NicAdmin.Probe (Branch)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.reject
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.restore
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.finishMtu
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.accept
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.attributeResult

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a : PlatformState} {i j k l t u h n : Nat} {r : Regs}

variable {dest : Addr} {v : BitVec 32}

theorem advanceStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cert : DirGuard n (view b) (fun y => y.pc = dest ∧ KeepsRegs [0] b.cpu.GPR y.regs ∧
      y.ram = b.cpu.external)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b (fun _ c => StringStep b c ∧ Advance w e dest b c) := by
  apply (pcHistory (guarded (sig := sig) (i := i) he h.toReady cert.direction)).weaken
  rintro j c ⟨path,_,step,live,y,⟨pc,keep,ram⟩,mt,frame⟩
  rw [ram] at frame
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1.1
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    exact Inputs.stable h.cpu.world (Inputs.tables hp)
  have regs : c.cpu.GPR = y.regs := mt.regs
  exact ⟨step,readyAfter h quiet live tables,mt.pc.trans pc,by rw [regs]; exact keep,frame⟩

theorem branchStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cert : DirGuard 2 (view b) (Branch dest (view b))) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 2 i b (fun _ c => StringStep b c ∧ Advance w e dest b c) := by
  apply advanceStringKept he h
  apply cert.weaken
  intro y out
  exact ⟨out.pc,by rw [out.regs]; exact KeepsRegs.refl _ _,out.ram⟩

theorem attrReturnKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (cert : DirGuard n (view b) (NicExec.AttrReturn.Returned r v (view b))) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b (AtResult w e sig r v i b) := by
  apply (pcHistory (guarded (i := i) (sig := sig) he ready.toReady cert.direction)).weaken
  rintro j c ⟨path,_,str,live,y,out,mt,fr⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1.1
  rw [out.ram] at fr
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable ready.cpu.world (Inputs.tables hp)
  have regs : c.cpu.GPR = y.regs := mt.regs
  refine ⟨readyAfter ready quiet live tables,mt.pc.trans out.pc,?_,?_,?_,?_,path,str,fr⟩
  · rw [regs,out.sp]
  · rw [regs,out.bp]
  · rw [regs,out.r14]
  · rw [regs,out.ax]

theorem hostFailureKept (host : HostReturn w e r b) (he : EnvValid c6iMetalLayout e)
    (bad : b.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 11 i b (AtResult w e sig r 0 i b) :=
  attrReturnKept he host.ready
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.reject (x := view b)
      host.pc host.sp host.saved bad)

theorem attrEpilogueKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209c19) (sp : b.cpu.GPR[4] = 0x123fd60)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 8 i b
      (AtResult w e sig r (b.cpu.GPR[14].setWidth 32) i b) :=
  attrReturnKept he ready
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.restore (x := view b) pc sp saved)

theorem mtuReturnKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209c16) (sp : b.cpu.GPR[4] = 0x123fd60)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 9 i b
      (AtResult w e sig r (b.cpu.GPR[0].setWidth 32) i b) :=
  attrReturnKept he ready
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.finishMtu (x := view b) pc sp saved)

theorem hostSuccessKept (host : HostReturn w e r b) (he : EnvValid c6iMetalLayout e)
    (ok : b.cpu.GPR[0].setWidth 32 ≠ 0) (tail : memLoad b.cpu.external 0x62a9e0 16 = 1) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 8 i b (AtRequest w e sig r i b) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.AttrReturn.accept (x := view b)
    host.pc host.sp host.bx host.cmd ok
  apply (pcHistory (guarded (i := i) (sig := sig) he host.ready.toReady cert.direction)).weaken
  rintro j c ⟨path,_,fields,live,z,⟨y,test,out⟩,mt,fr⟩
  rw [out.ram,test.ram] at fr
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1.1
  have frame : Frame (NicExec.AttrReturn.Kept w) b.cpu.external c.cpu.external := by
    have written : Frame (NicExec.AttrReturn.Kept w) b.cpu.external (memStore b.cpu.external 0x123fd58 0x2099ce#64) :=
      Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp.2 ⟨lo,hi⟩)
    exact written.trans (fr.mono fun _ hp => hp.1)
  have ready := readyAfter host.ready quiet live (frame.mono fun _ => NicExec.AttrReturn.Kept.tables live.cpu.world)
  have regs : c.cpu.GPR = z.regs := mt.regs
  have call := requestCall host tail ready (mt.pc.trans out.pc) (by rw [regs,out.sp])
    (by rw [regs,out.di]) frame fr
  refine ⟨call,?_,?_,?_,?_,?_,?_,?_,host.saved.frame
    (frame.mono fun _ hp => NicExec.AttrReturn.Kept.outer live.cpu.world (.inl hp)),path,fields,frame⟩
  · rw [regs,out.si]
  · rw [regs,out.dx]
  · rw [regs,out.cx]
  · rw [regs,out.keep 5 (by decide) (by decide),test.keep 5 (by decide) (by decide)]
    exact host.bp
  · rw [regs,out.keep 3 (by decide) (by decide),test.keep 3 (by decide) (by decide)]
    exact host.bx
  · rw [regs,out.keep 12 (by decide) (by decide),test.keep 12 (by decide) (by decide)]
    exact host.base
  · rw [regs,out.keep 14 (by decide) (by decide),test.zero]

theorem attrDownKept (out : AtResult w e sig r 0 i b j c) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 2 j c (Down w e sig r i b) := by
  have zero : (view c).regs[0].setWidth 32 = 0 := by
    change c.cpu.GPR[0].setWidth 32 = 0
    rw [out.result]
    rfl
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.attributeResult (x := view c) out.pc
  rw [Queue.resultPC,ite_eq_left zero] at cert
  apply (pcHistory (branchStringKept (i := j) (sig := sig) he out.ready cert)).weaken
  rintro k d ⟨path,_,fields,next⟩
  exact ⟨next.ready,next.pc,(next.regs 4 (by decide) (by decide)).trans out.sp,
    (next.regs 5 (by decide) (by decide)).trans out.bp,out.path.trans path,
    out.strings.trans fields,out.frame.trans next.frame,j,c,out,path,next⟩

theorem hostRejectedKept (host : HostReturn w e r b) (he : EnvValid c6iMetalLayout e)
    (bad : b.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 13 i b (Down w e sig r i b) :=
  (hostFailureKept host he bad).bind (m := 2) fun {_ _} out => attrDownKept out he

end Kernel.Proofs.Direct.NetRun.Early
