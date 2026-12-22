import Kernel.Proofs.SysCallAdminAqBytes
import Kernel.Proofs.DmaRunPollSlot

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {x y : View} {h : Nat}
  {op flag : BitVec 8}

theorem AqPosted.frame (post : AqPosted h op flag x y) (hh : h < 13) :
    Frame (fun p => ¬ AqByte h p) x.ram y.ram := by
  obtain ⟨r,dw,ram⟩ := post.ram
  have loc := aqSlot_nat h
  have mod : h % 32 = h := Nat.mod_eq_of_lt (by omega)
  have three : (Tx.adminSqEntryAddr h + 3).toNat = (Tx.adminSqEntryAddr h).toNat + 3 :=
    addr_sum _ 3 (by omega)
  rw [ram]
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · refine (headerFrame x.ram h op).trans (dw.frame.mono fun p hp hit => hp ?_)
    unfold FlowCert.offWords Window at hit
    unfold AqByte Window
    omega
  · intro p hp lo hi
    exact hp (by unfold AqByte Window; omega)

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem stackNotNic (hw : valid w) {p : Addr} (lo : 0x1220000 ≤ p.toNat)
    (hi : p.toNat < 0x1240000) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe p
  unfold DeviceSafe
  omega

theorem bellFrame {next : Addr} {off : Nat} {src : BitVec 3} {k j : Nat} {u v : PlatformState}
    (bell : DmaRun.Bell w e sig next off src k u j v) :
    Frame (fun p => Inputs p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) u.cpu.external v.cpu.external := by
  obtain ⟨l,z,o,_,_,mt,_,ret⟩ := bell.last
  exact fun p hp => (ret.frame p hp.2).trans (mt.mem p hp.1)

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
