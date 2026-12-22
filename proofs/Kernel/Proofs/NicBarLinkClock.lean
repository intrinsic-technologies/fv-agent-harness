import Kernel.Proofs.NicBarGroupInspect
import Kernel.Proofs.EntryRestoreStringClock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkClock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def outside (w : InitialWorld) (p : Addr) := Resume.StableByte w p ∧ ¬ Window 0x123fe78 24 p

structure Called (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (ret : Addr) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  pc : y.cpu.RIP = ret
  keep : KeepsRegs [0,1,2,6] x.cpu.GPR y.cpu.GPR
  string : StringStep x y
  frame : Frame (outside w) x.cpu.external y.cpu.external
  path : Span e sig (NicExec.Quiet w e sig) i x j y
  sample : ∃ tick : Addr, y.cpu.GPR[0] = NanoTime.nanos (tick - NanoTime.boot x.cpu.external)
    (NanoTime.mhz x.cpu.external)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {pc ret : Addr} {i j : Nat} {b x y : PlatformState}

theorem call (site : NanoTime.Invocation pc ret) (ok : (pc == 0x202310) = false)
    (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (ip : x.cpu.RIP = pc) (sp : x.cpu.GPR[4] = 0x123fe90) (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 19 i x
      (Called w e sig ret i x) := by
  have checked := LoaderBoundary.Direction.Checked.NanoTime.invocation site ok
  have cert := LoaderBoundary.Direction.Checked.NanoTime.guarded (x := view x)
    (s := 0x123fe78) checked ip sp (by decide) (by decide) nz
  have plan := StringStep.guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).weaken
  rintro j y ⟨path,_,str,post,u,⟨tick,out⟩,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  have frame : Frame (outside w) x.cpu.external y.cpu.external :=
    (out.frame.mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area x.cpu.external y.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable ready.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  have eq : y.cpu.GPR = u.regs := mt.regs
  exact ⟨NicAdmin.ready_quiet ready post quiet tables,mt.pc.trans out.pc,
    by rw [eq]; exact out.regs,str,frame,quiet,tick,by rw [eq]; exact out.ax⟩

theorem initial (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (ip : x.cpu.RIP = 0x2091d0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 19 i x
      (Called w e sig 0x2091d5 i x) :=
  call NanoTime.site2091d0 rfl he ready ip sp nz

theorem retry (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (ip : x.cpu.RIP = 0x20928d) (sp : x.cpu.GPR[4] = 0x123fe90)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 19 i x
      (Called w e sig 0x209292 i x) :=
  call NanoTime.site20928d rfl he ready ip sp nz

end Kernel.Proofs.Direct.NicBar.LinkClock
