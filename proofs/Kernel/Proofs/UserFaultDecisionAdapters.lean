import Kernel.Proofs.UserFaultProtectedPlan
import Kernel.Proofs.UserFaultCheckedResume
import Kernel.Proofs.UserFaultIdleRound
import Kernel.Proofs.AssemblySliceFaultExits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserRun (Prior UserMemory)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (exitStatus)
open Kernel.Proofs.Direct.SlotModel.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot slotNum)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n : Nat}
  {base a b c x y d u : PlatformState} {i : Fin 16} {v : Int} {hv : Hardware v}

def WideKeep (p : Addr) : Prop := Journal.Keep p ∨ Registry.fileBytes p

abbrev WideCert := AvoidCert WideKeep (Registry.PC.Site Registry.PC.Mx.Fixed)

omit [Kernel.Proofs.NetworkConfig] in
theorem wideRestorePop {a ret : Addr} {x : View} {r : Regs} (pc : x.pc = 0x201077)
    (sp : x.regs[4] = a) (area : ProcessRun.ExitArea a)
    (target : ret.toNat < 2^30) (h : ProcessRun.ExitSaved r a ret x.ram) :
    WideCert 6 x (ProcessRun.ExitRestored r a ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply AvoidCert.atPc pc
  slot_avoid_step (Registry.PC.Mx.mark _ _ SlotModel.ProcessRun.ip201077 rfl Registry.PC.Mx.unchanged) with [sp]
  slot_avoid_step (Registry.PC.Mx.mark _ _ SlotModel.ProcessRun.ip20107b rfl Registry.PC.Mx.unchanged) with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_avoid_step (Registry.PC.Mx.mark _ _ SlotModel.ProcessRun.ip20107c rfl Registry.PC.Mx.unchanged) with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  slot_avoid_step (Registry.PC.Mx.mark _ _ SlotModel.ProcessRun.ip20107e rfl Registry.PC.Mx.unchanged) with [BitVec.add_assoc]
  · exact src.sub 24 8 (by decide)
  slot_avoid_step (Registry.PC.Mx.mark _ _ SlotModel.ProcessRun.ip201080 rfl Registry.PC.Mx.unchanged) with [BitVec.add_assoc]
  · exact src.sub 32 8 (by decide)
  refine AvoidCert.retTo (Registry.PC.Mx.mark _ _ SlotModel.ProcessRun.ip201081 rfl Registry.PC.Mx.unchanged) ret target rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 40 8 (by decide)
  · exact h.fetch
  apply AvoidCert.done
  refine ⟨rfl,by simp [BitVec.add_assoc],?_,?_,?_,?_,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  · simpa using h.r14
  · simpa using h.r15
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,
    Ne.symm keep.2.2.2.1,Ne.symm keep.2.2.2.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem wideSchedule {x : View} (pc : x.pc = 0x200d7d) (sp : x.regs[4] = 0x123ff30)
    (bx : x.regs[3] = 0x123ff50) (ret : memLoad x.ram 0x123ff48 64 = 0x20749b) :
    WideCert 5 x (Scheduled x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Registry.PC.Mx.mark _ _ ip200d7d rfl Registry.PC.Mx.unchanged) with [bx]
  slot_avoid_step (Registry.PC.Mx.mark _ _ ip200d80 rfl Registry.PC.Mx.unchanged) with [sp]
  slot_avoid_step (Registry.PC.Mx.mark _ _ ip200d84 rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  slot_avoid_step (Registry.PC.Mx.mark _ _ ip200d85 rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  refine AvoidCert.jump (Registry.PC.Mx.mark _ _ ip200d86 rfl Registry.PC.Mx.unchanged) 0x201f30 (by decide +kernel)
    (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simp,ret,rfl⟩

theorem FaultExit.wideRestore (call : FaultExit w e sig l i v hv a b)
    (pc : c.cpu.RIP = 0x201077) (sp : c.cpu.GPR[4] = 0x123ff00)
    (saved : ProcessRun.ExitSaved b.cpu.GPR 0x123ff00 0x200d7d c.cpu.external)
    (fr : Frame (Window 0x123ff48 8) b.cpu.external c.cpu.external) :
    WideCert 11 (view c) (Scheduled (view c)) := by
  obtain ⟨_,_,bx,_,_,_,ret⟩ := call.arguments
  have word : memLoad c.cpu.external 0x123ff48 64 = 0x20749b :=
    (fr.load (a := 0x123ff48) (n := 64) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩).trans ret
  have pop := wideRestorePop (x := view c) pc sp ⟨by decide,by decide⟩ (by decide) saved
  refine pop.bind (k := 5) ?_
  intro y out
  have linked : memLoad y.ram 0x123ff48 64 = 0x20749b := by
    rw [out.ram]
    exact word
  apply (wideSchedule out.pc out.sp (out.bx.trans bx) linked).weaken
  intro z done
  exact ⟨done.pc,done.sp,done.arg,done.ret,done.ram.trans out.ram⟩

abbrev ProtectedFiles (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun q a c o => ProtectedControl w e sig q a c o ∧
    Frame Registry.fileBytes a.cpu.external c.cpu.external

theorem ProtectedControl.checked {o : StepObs} {q : Nat}
    (h : ProtectedControl w e sig q a c o) : Assembly.Slice.CheckedTick w e sig base q a c o :=
  dispatchCheckedTick h.1.1.1 h.1.2

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
