import Kernel.Proofs.ProcessOutsideWaitSpec
import Kernel.Proofs.ProcessSwitchRetryZero
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open SlotModel.SysTransition
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Keep (p : Addr) : Prop := PhysKeep p ∨ ReadByte p

omit [Kernel.Proofs.NetworkConfig] in
theorem records {p : Addr} (hp : ReadByte p) : FsRun.Records p := by
  rcases hp with tab | file
  · exact tab.records
  unfold FsRun.Records
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem bounds {p : Addr} (hp : Keep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp with phys | file
  · exact phys.bounds
  have := records file
  unfold FsRun.Records at this
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem notFree {p : Addr} (hp : ReadByte p) (r : Fin 16) :
    ¬ Direct.FamilyWait4.FreeWin r.val p := by
  unfold Direct.FamilyWait4.FreeWin
  rw [Direct.FamilyWait4.slot_toNat r.isLt]
  rcases hp with ((hint|metaBytes)|⟨i,fd⟩|⟨i,ofile⟩|⟨i,pipe⟩) | file
  · unfold Window at hint
    omega
  · omega
  · unfold Window at fd
    by_cases eq : i.val = r.val <;> omega
  · unfold Window at ofile
    omega
  · unfold Window at pipe
    omega
  omega

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
copy_replay Kernel.Proofs.OutsideWait [
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait.bounds
] in Kernel.Proofs.Direct.SlotModel.SysTransition.waitBodyS
  Kernel.Proofs.Direct.SlotModel.SysTransition.WaitKcS.pause
