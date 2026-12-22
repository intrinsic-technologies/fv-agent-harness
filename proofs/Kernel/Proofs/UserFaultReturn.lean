import Kernel.Proofs.UserFaultPath
import Kernel.Proofs.ScheduleRunIretTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserRun (Prior UserMemory DataFields)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.Schedule.UserReturn (ExitState)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
  {a b c d : PlatformState} {i : Fin 16} {v : Int} {hv : Hardware v}

theorem FaultExit.restoreCert (call : FaultExit w e sig l i v hv a b)
    (pc : c.cpu.RIP = 0x201077) (sp : c.cpu.GPR[4] = 0x123ff00)
    (saved : ProcessRun.ExitSaved b.cpu.GPR 0x123ff00 0x200d7d c.cpu.external)
    (fr : Frame (Window 0x123ff48 8) b.cpu.external c.cpu.external) :
    Trap.Cert 11 (view c) (Scheduled (view c)) := by
  obtain ⟨_,_,bx,_,_,_,ret⟩ := call.arguments
  have word : memLoad c.cpu.external 0x123ff48 64 = 0x20749b :=
    (fr.load (a := 0x123ff48) (n := 64) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩).trans ret
  have pop := ProcessRun.exit_restore (x := view c) pc sp ⟨by decide,by decide⟩ (by decide) saved
  apply Trap.Cert.ofSlot
  refine pop.bind (m := 5) ?_
  intro y out
  have linked : memLoad y.ram 0x123ff48 64 = 0x20749b := by
    rw [out.ram]
    exact word
  apply (schedule out.pc out.sp (out.bx.trans bx) linked).weaken
  intro z endState
  exact ⟨endState.pc,endState.sp,endState.arg,endState.ret,endState.ram.trans out.ram⟩

structure AtScheduler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (l : Nat) (c d : PlatformState) : Prop extends SchedulerReached w e c d where
  history : History sig l c d
  gdt : WordAt d.cpu.external 0x1200018 0x00cf13000000ffff
  fields : DataFields d.cpu

theorem AtScheduler.arguments (h : AtScheduler w e sig l c d) :
    d.cpu.RIP = 0x201f30 ∧ d.cpu.GPR[4] = 0x123ff48 ∧ d.cpu.GPR[7] = 0x123ff50 ∧
      memLoad d.cpu.external 0x123ff48 64 = 0x20749b :=
  ⟨h.run.pc,h.run.sp,h.run.arg,h.run.ret⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
