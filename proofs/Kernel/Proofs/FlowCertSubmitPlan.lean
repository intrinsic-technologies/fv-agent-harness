import Kernel.Proofs.FlowCertSubmitStart
import Kernel.Proofs.FlowCertSubmitCq
import Kernel.Proofs.FlowCertSubmitFinish
import Kernel.Proofs.FlowCertSubmitRssReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure SubmitResult (w : InitialWorld) (e : PlatformEnv) (r : Regs) (ret value : Addr)
    (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = ret
  sp : c.cpu.GPR[4] = 0x123fe90
  bp : c.cpu.GPR[5] = r[5]
  bx : c.cpu.GPR[3] = r[3]
  r14 : c.cpu.GPR[14] = r[14]
  ax : c.cpu.GPR[0] = value
  regs : KeepsRegs [0,1,3,4,5,14] b.cpu.GPR c.cpu.GPR
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

structure SubmitRx (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209fb0
  ax : c.cpu.GPR[0] = 0
  cx : c.cpu.GPR[1] = 0
  regs : KeepsRegs [0,1] b.cpu.GPR c.cpu.GPR
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
variable {i j n : Nat} {r : Regs} {ret value : Addr}

theorem submitStillReady (h : NicBar.Ready w e b) (live : Live.Ready w e c)
    (path : Span e sig (NicExec.Guarded w e sig) i b j c)
    (fr : Frame (Resume.StableByte w) b.cpu.external c.cpu.external) : NicBar.Ready w e c := by
  refine NicExec.readyAfter h (path.map fun _ _ _ _ _ g => g.1) live ?_
  exact fr.mono fun _ hp => Inputs.stable h.cpu.world (by simp [Inputs,hp])

theorem SubmitResult.ofExit {y : View} (h : NicBar.Ready w e b)
    (path : Span e sig (NicExec.Guarded w e sig) i b j c) (live : Live.Ready w e c)
    (done : SubmitExit r ret value (view b) y) (hc : Matches y (view c))
    (kept : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    SubmitResult w e r ret value b c := by
  have fr : Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
    rw [done.ram] at kept
    exact kept
  have regs : c.cpu.GPR = y.regs := hc.regs
  refine ⟨submitStillReady h live path fr,hc.pc.trans done.pc,
    by rw [regs]; exact done.sp,by rw [regs]; exact done.bp,
    by rw [regs]; exact done.bx,by rw [regs]; exact done.r14,
    by rw [regs]; exact done.ax,by rw [regs]; exact done.regs,fr⟩

theorem SubmitResult.cq {id : BitVec 16} (done : SubmitResult w e r ret value b c)
    (rep : CqStack id b.cpu.external) : CqStack id c.cpu.external := by
  apply rep.frame
  apply done.frame.mono
  intro p hp
  apply Inputs.stable done.ready.cpu.world
  left
  unfold Workspace
  unfold Window at hp
  omega

theorem SubmitRx.ofRoute {y : View} (h : NicBar.Ready w e b)
    (path : Span e sig (NicExec.Guarded w e sig) i b j c) (live : Live.Ready w e c)
    (done : SubmitRoute 0x209fb0 0 (view b) y) (hc : Matches y (view c))
    (kept : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    SubmitRx w e b c := by
  have fr : Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
    rw [done.ram] at kept
    exact kept
  have regs : c.cpu.GPR = y.regs := hc.regs
  exact ⟨submitStillReady h live path fr,hc.pc.trans done.ip,
    by rw [regs]; exact done.ax,by rw [regs]; exact done.count,by rw [regs]; exact done.regs,fr⟩

end Kernel.Proofs.Direct.FlowCert
