import Kernel.Proofs.ProcessRunExecDenyPhysical
import Kernel.Proofs.RoleLoaderDebugProtected
import Kernel.Proofs.AssemblyLocalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly.Slice (ExecClosed AnswerStop)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExecVisit execDeniedTyped outsideExec role_exec)
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeepW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem execDeniedFrames {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b d : PlatformState} {k n l : Nat} {i : Fin 16} {ip : Addr}
    (v : ExecVisit w e sig b k n i ip l d) :
    Frame (FreshKeepW i) (traceWith e sig b k).cpu.external d.cpu.external ∧
    Frame (Window 0x62a9c0 22) (traceWith e sig b k).cpu.external d.cpu.external := by
  constructor
  · apply v.frame.mono
    rintro p ⟨⟨inp,out,whereAt⟩,_⟩
    refine ⟨⟨out,?_⟩,inp⟩
    unfold Window
    rcases whereAt with low | driver | tables
    · omega
    · omega
    · unfold BootPT.area at tables
      omega
  · apply v.frame.mono
    intro p hp
    unfold Window at hp
    refine ⟨?_,.inl (.inl ⟨by omega,by omega⟩)⟩
    unfold outsideExec OutsideCall Direct.Schedule.OutsideTF Window
    rw [Direct.Schedule.procTF_nat]
    omega

end Kernel.Proofs.Direct.NetRun.DenialVisit
