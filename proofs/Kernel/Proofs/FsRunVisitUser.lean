import Kernel.Proofs.FsRunRecorded
import Kernel.Proofs.FsRecoverySliceRegistry
import Kernel.Proofs.FsRunReturnUser
import Kernel.Proofs.ProcessDescriptorsHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

open Kernel.Proofs.Direct.SlotModel.SysTransition (PidVisit GuardBytes)
open Kernel.Proofs.Direct.SlotModel.Schedule (VisitStep Visit successor)
open Kernel.Proofs.Direct.Schedule (Recorded)
variable {l n t : Nat} {entry : Addr}

theorem visit_position
    (run : memLoad c.cpu.external (ProcessRun.fieldAddr (successor i) 688) 32 = 1)
    (visit : Visit w e sig i entry sp l c t z) :
    ProcessRun.field z (successor i) lm.procStateOff = 1 ∧
    ramReadU32 z.cpu.external lm.currentSlotAddr = (successor i).val.toUInt32 := by
  obtain ⟨_,a,_,_,_,changed,_,fresh⟩ := visit
  obtain ⟨_,_,_,_,_,_,rest,pop,_,_,out,_⟩ := fresh
  have role := (SlotModel.FsRecovery.Slice.switch_registry (i := i) changed.frame).1
  have active : ProcessRun.field a (successor i) lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((ProcessRun.role_read (c := a) role (successor i)
      (off := 688) (by decide) (by decide)).trans run)
  have guards := (pop_guards rest pop).trans (out.entered.frame.mono fun _ => GuardBytes.input)
  exact restored_position (a := a) (c := z) changed.atRestore.active active guards

theorem visit_user (p : PidVisit w e sig b j n i ip l c)
    (u : Assembly.User w e sig b j (traceWith e sig b j) i)
    (run : memLoad c.cpu.external (ProcessRun.fieldAddr (successor i) 688) 32 = 1)
    (path : Span e sig (Registry.PC.protect (Recorded e sig (VisitStep w e sig i))) l c t z)
    (visit : Visit w e sig i entry sp l c t z)
    (cpu : UserRun.AtUser w sig t (successor i) z)
    (descriptors : UserRun.TableFrame b z) (dev : Assembly.Device w e sig b t z) :
    Assembly.User w e sig b t z (successor i) := by
  have pos := visit_position run visit
  obtain ⟨_,_,_,roles,channels,_,files,bal,ends,_⟩ := visit_prefix p u path
  obtain ⟨before,covered,atL⟩ := p.index
  have fixed := (ProcessDescriptors.Fixed.pidVisit p u.system.fixed).framed
    ⟨j,by omega,p.issued.call.entered.1⟩ atL covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  exact ⟨cpu,⟨roles,channels,files,bal,ends,descriptors,cpu.ready.memory,dev,fixed⟩,pos.1,pos.2⟩

end Kernel.Proofs.Direct.FsRun
