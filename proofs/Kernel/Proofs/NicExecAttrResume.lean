import Kernel.Proofs.NicExecAttrDecision
import Kernel.Proofs.NicExecAttrHost
import Kernel.Proofs.NicAdminSubmitPlan
import Kernel.Proofs.NicAdminMacAbort

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.AttrReturn
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c d : PlatformState} {i j k l n : Nat} {r : Regs} {v : BitVec 32}

def Outer (p : Addr) := Window 0x123fe60 48 p ∨ Window 0x123ff18 64 p

theorem original (start : AdminStart w e sig l a i b)
    (host : NicAdmin.Attr.HostCall w e sig model b j c) :
    Bytes c.cpu.external 0x123ff18 64 FlowCert.attributeByte := by
  obtain ⟨_,_,_,_,hist⟩ := start.history
  apply hist.entry.cmd.frame host.frame (by decide)
  intro p hp
  refine ⟨protectedOfWorkspace host.ready.cpu.world ?_,?_⟩
  · unfold Window at hp
    unfold Workspace
    omega
  · unfold Window at hp ⊢
    omega

structure HostReturn (w : InitialWorld) (e : PlatformEnv) (r : Regs) (d : PlatformState) : Prop where
  ready : NicBar.Ready w e d
  pc : d.cpu.RIP = 0x2099ae
  sp : d.cpu.GPR[4] = 0x123fd60
  bp : d.cpu.GPR[5] = 0x123fe80
  bx : d.cpu.GPR[3] = 0x123fe98
  base : d.cpu.GPR[12] = 0xb2d05e00
  cmd : d.cpu.GPR[15] = 0x123ff18
  saved : NicAdmin.Attr.Saved r d.cpu.external
  bytes : Bytes d.cpu.external 0x123ff18 64 FlowCert.attributeByte

theorem resume (start : AdminStart w e sig l a i b)
    (host : NicAdmin.Attr.HostCall w e sig model b j c)
    (ready : NicBar.Ready w e d) (pc : d.cpu.RIP = 0x2099ae)
    (sp : d.cpu.GPR[4] = 0x123fd60) (regs : KeepsRegs [0,1,2,4,6,7,8] c.cpu.GPR d.cpu.GPR)
    (frame : Frame Outer c.cpu.external d.cpu.external) : HostReturn w e b.cpu.GPR d := by
  have bytes := original start host
  have saved := host.saved
  obtain ⟨_,_,cfg,entry,_,_⟩ := host.history
  obtain ⟨_,_,pro,_,bar⟩ := cfg.history
  have base : c.cpu.GPR[12] = 0xb2d05e00 := by
    rw [entry.regs 12 (by decide) (by decide),bar.regs,pro.base]
  exact ⟨ready,pc,sp,(regs 5 (by decide) (by decide)).trans entry.bp,
    (regs 3 (by decide) (by decide)).trans ((entry.regs 3 (by decide) (by decide)).trans cfg.bx),
    (regs 12 (by decide) (by decide)).trans base,
    (regs 15 (by decide) (by decide)).trans ((entry.regs 15 (by decide) (by decide)).trans cfg.cmd),
    saved.frame (frame.mono fun _ => Or.inl),bytes.frame frame (by decide) (fun _ => Or.inr)⟩

structure AtResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (v : BitVec 32) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x208e96
  sp : c.cpu.GPR[4] = 0x123fe90
  bp : c.cpu.GPR[5] = r[5]
  base : c.cpu.GPR[14] = r[14]
  result : c.cpu.GPR[0] = v.setWidth 64
  path : Span e sig (PC.protect (Guarded w e sig)) i b j c
  strings : StringStep b c
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem returnPlan (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (cert : LoaderBoundary.Direction.Guard n (view b) (Returned r v (view b))) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b (AtResult w e sig r v i b) := by
  apply (StringStep.guarded (i := i) (sig := sig) he ready.toReady cert.direction).history.weaken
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

theorem HostReturn.failure (host : HostReturn w e r b) (he : EnvValid c6iMetalLayout e)
    (bad : b.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 11 i b (AtResult w e sig r 0 i b) :=
  returnPlan he host.ready
    (LoaderBoundary.Direction.Checked.NicExec.AttrReturn.reject (x := view b)
      host.pc host.sp host.saved bad)

theorem epilogue (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209c19) (sp : b.cpu.GPR[4] = 0x123fd60)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 8 i b
      (AtResult w e sig r (b.cpu.GPR[14].setWidth 32) i b) :=
  returnPlan he ready
    (LoaderBoundary.Direction.Checked.NicExec.AttrReturn.restore (x := view b) pc sp saved)

theorem mtuReturn (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209c16) (sp : b.cpu.GPR[4] = 0x123fd60)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 9 i b
      (AtResult w e sig r (b.cpu.GPR[0].setWidth 32) i b) :=
  returnPlan he ready
    (LoaderBoundary.Direction.Checked.NicExec.AttrReturn.finishMtu (x := view b) pc sp saved)

end Kernel.Proofs.Direct.NicExec.AttrReturn
