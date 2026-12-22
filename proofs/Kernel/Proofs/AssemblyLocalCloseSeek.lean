import Kernel.Proofs.FamilyForkLocalRefused
import Kernel.Proofs.AssemblyVisitLseek
import Kernel.Proofs.SlotClosePlan

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.ProcessRun (fdBytes)
open SlotModel.FsRecovery.Close (OutsideTable)
open SlotModel.FsRecovery.SysClose (Keep keep_low keep_mid)
open SlotModel.SysSeek (SeekKeep seek_low seek_mid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem closeSeekPeer {i v : Fin 16} (ne : v ≠ i) {p : Addr} (hp : fdBytes v p) :
    Keep i p ∧ SeekKeep i p := by
  obtain ⟨inp,out⟩ := queued_fds ne hp
  have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := v.isLt
  unfold fdBytes Window at hp
  have off : OutsideTable i p := by
    unfold OutsideTable
    by_cases lt : i.val ≤ v.val <;> omega
  have low : p.toNat < 0x211d60 := by omega
  exact ⟨keep_low inp out off low,seek_low inp out off low⟩

theorem closeSeekFilter (i : Fin 16) {p : Addr} (hp : Window 0x62a9c0 22 p) :
    Keep i p ∧ SeekKeep i p := by
  obtain ⟨inp,out⟩ := queued_filter (i := i) hp
  unfold Window at hp
  exact ⟨keep_mid inp out (by omega) (by omega),seek_mid inp out (by omega) (by omega)⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
