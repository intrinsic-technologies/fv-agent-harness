import Kernel.Proofs.NicExecAttributePlan
import Kernel.Proofs.NicExecQueuePlan
import Kernel.Proofs.RegistryPCFlowSites
import Kernel.Proofs.RegistryPCGuard
import Kernel.Proofs.NicExecAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed NicExec.Attributes.run
registry_mixed NicExec.Queue.txCq
registry_mixed NicExec.Queue.txSq
registry_mixed NicExec.Queue.rxCq
registry_mixed NicExec.Queue.rxSq

end Kernel.Proofs.Registry.PC

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b c : PlatformState} {x y : View} {ret : Addr} {cmd : ByteArray}

namespace Attributes

theorem protectedPlan (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208e96) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0)
    (mac : b.cpu.GPR[0].setWidth 32 ≠ 0 → MacCompare.Equal b.cpu.external) :
    ∃ n, n ≤ 66 ∧ Resume.PlanCost e sig (Registry.PC.protect (Guarded w e sig)) n i b (fun _ c => Exit w e b c) := by
  obtain ⟨n,le,cert⟩ := Registry.PC.Checked.NicExec.Attributes.run (x := view b) pc sp bp mac
  refine ⟨n,le,(Registry.PC.followGuard (i := i) (sig := sig) he h.toReady cert).history.weaken ?_⟩
  rintro j c ⟨path,_,live,y,out,hc,stable⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ g => g.1.1
  have frame : Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x123fe80 16 p)
      b.cpu.external c.cpu.external :=
    Frame.trans (out.frame.mono fun _ hp => hp.2) (stable.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  have regs : c.cpu.GPR = y.regs := hc.regs
  exact ⟨readyAfter h quiet live tables,hc.pc.trans out.pc,by rw [regs]; exact out.sp,
    by rw [regs]; exact out.bp,by rw [regs]; exact out.keep,frame⟩

end Attributes

namespace Queue

theorem scheduleProtected (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (proof : Registry.PC.Guard n (view b) (Call ret x)) (reg : KeepsRegs [0] b.cpu.GPR x.regs)
    (fl : x.flags = b.cpu.RFLAGS) (payload : Bytes x.ram 0x123ff60 64 (fun i => cmd[i]!))
    (fr : Frame Outside b.cpu.external x.ram) :
    Resume.PlanCost e sig (Registry.PC.protect (Guarded w e sig)) n i b (fun _ c => Entry w e cmd ret b c) := by
  apply (Registry.PC.followGuard (sig := sig) (i := i) he h.toReady proof).history.weaken
  rintro j c ⟨path,_,live,y,done,hc,kept⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ g => g.1.1
  have frame : Frame (fun p => Resume.StableByte w p ∧ Outside p)
      b.cpu.external c.cpu.external :=
    Frame.trans ((done.frame (b := b) fr).mono fun _ hp => hp.2) (kept.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Outside Window
    omega
  have regs : c.cpu.GPR = y.regs := hc.regs
  refine ⟨readyAfter h quiet live tables,hc.pc.trans done.pc,by rw [regs]; exact done.sp,
    by rw [regs]; exact done.bp,by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    ?_,hc.flags.trans (done.flags.trans fl),?_,?_,frame⟩
  · rw [regs]
    intro j hj free
    exact (done.regs j hj (by simp at free ⊢; omega)).trans (reg j hj (by simp at free ⊢; omega))
  · apply (Call.bytes (cmd := cmd) done payload).frame hc.mem (by decide)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · have word : WordAt y.ram 0x123fe88 ret := by rw [done.ram]; exact WordAt.write _ _ _
    apply word.frame hc.mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem txCqProtected (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f24) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (Registry.PC.protect (Guarded w e sig)) 16 i b
      (fun _ c => Entry w e FlowCert.txCqBytes 0x208f91 b c) :=
  scheduleProtected (cmd := FlowCert.txCqBytes) he h (Registry.PC.Checked.NicExec.Queue.txCq (x := view b) pc sp bp)
    (KeepsRegs.refl _ _) rfl
    (cqBytes b.cpu.external 2 0x1603000) (cqFrame b.cpu.external 2 0x1603000)

theorem txSqProtected (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208fab) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0)
    (read : memLoad b.cpu.external 0x123fee0 16 = 0) :
    Resume.PlanCost e sig (Registry.PC.protect (Guarded w e sig)) 19 i b
      (fun _ c => Entry w e FlowCert.txSqBytes 0x209028 b c) :=
  scheduleProtected (cmd := FlowCert.txSqBytes) he h (Registry.PC.Checked.NicExec.Queue.txSq (x := view b) pc sp bp read)
    (keepId (view b) 0) rfl
    (sqBytes b.cpu.external 0x20 0 0x1604000) (sqFrame b.cpu.external 0x20 0 0x1604000)

theorem rxCqProtected (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209030) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (Registry.PC.protect (Guarded w e sig)) 16 i b
      (fun _ c => Entry w e FlowCert.rxCqBytes 0x20909d b c) :=
  scheduleProtected (cmd := FlowCert.rxCqBytes) he h (Registry.PC.Checked.NicExec.Queue.rxCq (x := view b) pc sp bp)
    (KeepsRegs.refl _ _) rfl
    (cqBytes b.cpu.external 4 0x1605000) (cqFrame b.cpu.external 4 0x1605000)

theorem rxSqProtected (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x2090b7) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0)
    (read : memLoad b.cpu.external 0x123fee0 16 = 1) :
    Resume.PlanCost e sig (Registry.PC.protect (Guarded w e sig)) 19 i b
      (fun _ c => Entry w e FlowCert.rxSqBytes 0x209134 b c) :=
  scheduleProtected (cmd := FlowCert.rxSqBytes) he h (Registry.PC.Checked.NicExec.Queue.rxSq (x := view b) pc sp bp read)
    (keepId (view b) 1) rfl
    (sqBytes b.cpu.external 0x40 1 0x1606000) (sqFrame b.cpu.external 0x40 1 0x1606000)

end Queue
end Kernel.Proofs.Direct.NicExec
