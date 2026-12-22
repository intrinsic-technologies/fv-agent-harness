import Kernel.Proofs.VisitExitGroup
import Kernel.Proofs.AssemblyLocalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {i : Fin 16} {ip : Addr} {k l n : Nat}

theorem exitKeepW (h : AtExit w e sig b k n i ip l y) :
    Frame (RunGuardCold.Fresh.FreshKeepW i) (traceWith e sig b k).cpu.external y.cpu.external := by
  apply h.frame.mono
  rintro p ⟨⟨inp,out,place⟩,_⟩
  refine ⟨⟨out,?_⟩,inp⟩
  unfold Window
  rcases place with low | mid | pt
  · omega
  · omega
  · unfold BootPT.area at pt
    omega

theorem exitFilter (h : AtExit w e sig b k n i ip l y) :
    Frame (Window 0x62a9c0 22) (traceWith e sig b k).cpu.external y.cpu.external := by
  apply h.frame.mono
  intro p hp
  unfold Window at hp
  have tf := Direct.Schedule.procTF_nat i
  have ii := i.isLt
  refine ⟨⟨?_,?_⟩,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  · unfold SlotModel.SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
    omega
  · unfold Window
    omega

theorem exitLocal : LocalRow (fun r _ _ _ => r = 25) Assembly.Slice.ExitStop := by
  intro w e sig b k i n ip entry call ok
  obtain ⟨m,pos,plan⟩ := exitVisit entry.backedVisit.forgetBacking call ok
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l y ⟨path,_,stop,tr⟩
  refine ⟨stop,tr,?_⟩
  obtain ⟨⟨_,src,_,_,_,ex⟩,_⟩ := stop
  have run : SlotModel.Schedule.stateWord y.cpu.external i = 1 :=
    (Direct.ProcessRun.field_load y i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (ex.runnable src))
  exact entry.freshLocal path ex.selected.ready.core.priv run (exitKeepW ex) (exitFilter ex)

end Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
