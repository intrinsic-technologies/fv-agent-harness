import Kernel.Proofs.SysCallAdminAq
import Kernel.Proofs.FlowCertAdminHeader
import Kernel.Proofs.NicAdminWire

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.NicAdmin.Submit (header)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x : View} {h : Nat}

theorem headerFrame (m : Ram) (h : Nat) (op : BitVec 8) :
    Frame (fun p => ¬ AqByte h p) m (header m h op) := by
  have loc := aqSlot_nat h
  have mod := Nat.mod_lt h (show 32 > 0 by decide)
  have two : (Tx.adminSqEntryAddr h + 2).toNat = (Tx.adminSqEntryAddr h).toNat + 2 :=
    addr_sum _ 2 (by omega)
  unfold header
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by omega) ?_) (by omega) ?_
  · intro p hp lo hi
    exact hp ⟨lo,by omega⟩
  · intro p hp lo hi
    exact hp ⟨by omega,by omega⟩

theorem AqPosted.bytes {cmd : ByteArray} {y : View}
    (post : AqPosted h cmd[2]!.toBitVec (cmd[3]! ||| 1).toBitVec x y) (hh : h < 13)
    (body : ∀ j, 4 ≤ j → j < 64 → peek x.ram (0x123fe90 + BitVec.ofNat 64 j) = some cmd[j]!) :
    NicAdmin.AqBytes y.ram h (NicAdmin.wire h cmd) := by
  obtain ⟨r,dw,ram⟩ := post.ram
  rw [ram]
  have loc := aqSlot_nat h
  have mod : h % 32 = h := Nat.mod_eq_of_lt (by omega)
  have hd : FlowCert.AdminHeader h cmd x.ram (header x.ram h cmd[2]!.toBitVec) :=
    .ofFrame (Frame.refl _)
  have off (j : Nat) (hj : j < 4) : FlowCert.offWords (Tx.adminSqEntryAddr h) 1 16
      (Tx.adminSqEntryAddr h + BitVec.ofNat 64 j) := by
    unfold FlowCert.offWords Window
    rw [addr_sum _ _ (by omega)]
    omega
  have off2 : FlowCert.offWords (Tx.adminSqEntryAddr h) 1 16 (Tx.adminSqEntryAddr h + 2) := by
    have two : (Tx.adminSqEntryAddr h + 2).toNat = (Tx.adminSqEntryAddr h).toNat + 2 :=
      addr_sum _ 2 (by omega)
    unfold FlowCert.offWords Window
    rw [two]
    omega
  have cmdAt (j : Nat) (lo : 4 ≤ j) (hi : j < 64) :
      peek (header x.ram h cmd[2]!.toBitVec) (0x123fe90 + BitVec.ofNat 64 j) = some cmd[j]! := by
    have lit : (0x123fe90 : Addr).toNat = 0x123fe90 := rfl
    have at' : ((0x123fe90 : Addr) + BitVec.ofNat 64 j).toNat = (0x123fe90 : Addr).toNat + j :=
      addr_sum _ j (by omega)
    refine (headerFrame x.ram h _ _ ?_).trans (body j lo hi)
    unfold AqByte Window
    omega
  have id : BusMemory.ValueAt r (Tx.adminSqEntryAddr h) (BitVec.ofNat 16 h) :=
    fun j hj => (dw.frame _ (off j (by omega))).trans (hd.id j hj)
  have opcode : peek r (Tx.adminSqEntryAddr h + 2) = some cmd[2]! :=
    (dw.frame _ off2).trans hd.opcode
  refine NicAdmin.submit_owner (by omega) cmd id opcode fun j lo hi => ?_
  have cell := dw.written (j/4) (by omega) (by omega) (j%4) (by omega)
  rw [FlowCert.dwordByte] at cell
  have before := BusMemory.of_present (header x.ram h cmd[2]!.toBitVec)
    (FlowCert.dword 0x123fe90 (j/4)) 32 (fun i hi' => by
      have eq := FlowCert.dwordByte 0x123fe90 (4*(j/4)+i)
      rw [show (4*(j/4)+i)/4 = j/4 by omega,show (4*(j/4)+i)%4 = i by omega] at eq
      rw [eq,cmdAt _ (by omega) (by omega)]
      rfl) (j%4) (by omega)
  rw [FlowCert.dwordByte] at before
  exact cell.trans (before.symm.trans (cmdAt j lo hi))

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
