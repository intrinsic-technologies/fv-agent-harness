import Kernel.Proofs.ChildRowScalar
import Kernel.Proofs.ChildRowReadHeaders
import Kernel.Proofs.ProcessPipeVectorRowsHeader

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem passiveHeaders {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {J : Addr → UInt8 → Prop} {c d start : PlatformState} {o : StepObs}
    {u t : Nat} {i : Fin 16} (hw : valid w)
    (step : CodeCheck (fun _ => False) J w e sig
      (TameKcR C ChildKeep.Wide.ParkKeep e sig) t c d o) :
    Wide.Checks true w e sig C J i (view start) false u start t c d o := by
  have tame := step.check
  have old : CodeCheck (fun _ => False) J w e sig
      (TameKcR C ChildKeep.ParkKeep e sig) t c d o :=
    ⟨⟨step.1.1,⟨fun q v mem hq => tame.1.1 q v mem
      (ChildKeep.Wide.ParkKeep.old hq),tame.1.2⟩,tame.2⟩,step.2⟩
  have rows := passiveRead (i := i) (start := start) (u := u) hw old
  have all := ChildKeep.Wide.ParkKeep.trap step.1.1.1 hw tame.1.1
  exact ⟨⟨rows.1,ChildKeep.Wide.ParkKeep.headers all⟩,rows.2⟩

theorem wideScalar (consume : ReadCommit) (lookup : Wide.Lookup) : Wide.Scalar true := by
  intro w e sig C i s ret j a he ready seg Ci h st ctx fs arg hret kc
  obtain ⟨pending,n,cert⟩ := lookup ready.world Ci h st ctx fs arg
  refine runScalar (sig := sig) (j := j) (i := i) (C := C)
    (P := Wide.Checks true w e sig C (SlotModel.UserCopy.Bulk.slotStores true i)
      i (view a) false j a) consume he ready seg h hret kc cert
    ChildKeep.Wide.park_kstack (fun _ hp => ChildKeep.Wide.ParkKeep.nmi hp)
    (fun p => avoidHeaders (ReadKeep.parked.avoid p))
    (fun step => passiveHeaders (i := i) (start := a) (u := j) ready.world step) ?_
  intro p l b t c d o pre selected step
  obtain ⟨old,hdr⟩ := step.headers ready.world
  have rows := activeRead pre selected old
  exact ⟨⟨rows.1,hdr⟩,rows.2⟩

end Kernel.Proofs.Direct.ChildRow
