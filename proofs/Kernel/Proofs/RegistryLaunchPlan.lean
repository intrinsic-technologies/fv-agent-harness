import Kernel.Proofs.RegistryReturnPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Direct Direct.Schedule.UserReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a c : PlatformState} {i j cut : Nat} {ip sp : Addr}

theorem Scheduled.launch_plan (h : Scheduled w e sig b online i a)
    (he : EnvValid c6iMetalLayout e)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) (ipLow : ip.toNat < 2^47)
    (spLow : sp.toNat < 2^47) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0) :
    Resume.PlanCost e sig (PC.protect (LaunchStep w e sig)) 157 i a
      (Returned w e sig b online ip sp (SysTransition.sanitize 2)) := by
  have cert := PC.Checked.SlotModel.Schedule.initial_return (x := view a)
    pc r12 tf rsp rd ctx ipLow spLow
  have start := PC.followKernel (i := i) (sig := sig) (SlotModel.kernelHandler he)
    h.ready h.kernel cert (.refl _)
  refine (start.history.map (Q := PC.protect (LaunchStep w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).bind (m := 1) ?_
  rintro j c ⟨path,_,ready,kernel,keep,_,z,⟨y,r,p,stack,zero⟩,mt⟩
  have hf : Frame schedulerBytes a.cpu.external c.cpu.external :=
    (scheduler_return r p).trans (mt.mem.mono fun _ => scheduler_inputs)
  have current : Inside schedulerBytes 0x20d1f0 4 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inr (.inr ⟨lo,hi⟩))⟩
  have ax : c.cpu.GPR[0] = 0 := (congrArg (·[0]) mt.regs).trans zero
  have sp' : c.cpu.GPR[4] = 0x123ffd8 := (congrArg (·[4]) mt.regs).trans p.sp
  have endState := h.block (path.map fun _ _ _ _ _ check => check.1) ready kernel hf
  have waiting : Waiting w e sig b online ip sp (SysTransition.sanitize 2) j c :=
    ⟨endState,mt.pc.trans p.pc,ax,keep.root.trans root,(hf.load (n := 32) current).trans cur,
      AtReturn.of_slot ready kernel.segments kernel.data (stack.frame mt.mem) sp' ipLow⟩
  exact waiting.plan he

end Kernel.Proofs.Registry
