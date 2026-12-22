import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.FsSyscallSeekRun

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

abbrev Cert := LeafCert ReleaseAll

theorem avoid_high {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x62a9e2 ≤ a.toNat ∧ a.toNat + n/8 ≤ 2^64) = true) :
    Avoids (Widen ReleaseAll) (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true check
  have old := Body.avoid_high (v := v) mac flag (decide_eq_true (by omega))
  apply widenStore old hi
  intro q hq miss
  have := miss.bounds
  unfold Window at hq
  omega

theorem avoid_offset (k : Fin 128) (v : Addr) :
    Avoids (Widen ReleaseAll) (Write.store (ofileAddr k.val + 16) v).journal := by
  have old := Body.avoid_offset k v
  have := ofileAddr_bounds k.isLt
  have off : (ofileAddr k.val + 16).toNat = (ofileAddr k.val).toNat + 16 :=
    addr_sum _ 16 (by omega)
  apply widenStore old (by omega)
  intro p hp miss
  have := miss.bounds
  unfold Window at hp
  omega

leaf_replay Kernel.Proofs.Direct.SlotModel.SysSeek.Body keeping Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseAll for
  checkFd check202b4b readFd found push loadKind invalidRet popRet other directory
  whenceSet whenceEnd whenceCur loadCur loadEnd zero addSign storeRet overflowTest
  restore arithTail arithFrom regularTail otherTail kindTail run

open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
open Kernel.Proofs.Direct.FsRun (Balanced)
open Kernel.Proofs.Direct.NetRun (Ledger)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k j : Nat} {i : Fin 16} {x : View}

end Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
