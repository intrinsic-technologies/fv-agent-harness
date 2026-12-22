import Kernel.Proofs.NicBarNetTxPeers
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.SysTransitionAnswer

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {ip : Addr} {j k l n : Nat} {p : Addr}

theorem table_keep (hp : Direct.FsRun.TableBytes p) : TxKeep p := by
  have inp : Inputs p := Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)
  have rr := Direct.FsRun.TableBytes.records hp
  unfold Direct.FsRun.Records at rr
  refine txKeep_low inp ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [tf0]
  rcases hp with (h|h) | ⟨i,h⟩ | ⟨q,h⟩ | ⟨q,h⟩
  all_goals first | omega | (unfold Window at h; omega) | (unfold Window at h; have := i.isLt; omega)

theorem answer_present {x : View} {r : Addr} {m : Ram} (words : AnswerWords 0 x r m) {q : Addr}
    (lo : 0x20d410 ≤ q.toNat) (hi : q.toNat < 0x20d4c0) : (peek m q).isSome = true := by
  have hk : (q.toNat - 0x20d410) / 8 < 22 := by omega
  have hr : (q.toNat - 0x20d410) % 8 < 8 := Nat.mod_lt _ (by decide)
  have word := words ((q.toNat - 0x20d410) / 8) hk ((q.toNat - 0x20d410) % 8) hr
  have e1 : (Direct.Schedule.cell (Direct.Schedule.procTF 0) ((q.toNat - 0x20d410) / 8)).toNat =
      0x20d410 + 8 * ((q.toNat - 0x20d410) / 8) := by
    unfold Direct.Schedule.cell
    rw [addr_sum _ _ (by rw [tf0]; omega),tf0]
  have eq : Direct.Schedule.cell (Direct.Schedule.procTF 0) ((q.toNat - 0x20d410) / 8) +
      BitVec.ofNat 64 ((q.toNat - 0x20d410) % 8) = q := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_sum _ _ (by rw [e1]; omega),e1]
    omega
  exact Option.isSome_iff_exists.mpr ⟨_,eq ▸ word⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
