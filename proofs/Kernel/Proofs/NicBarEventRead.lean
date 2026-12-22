import Kernel.Proofs.NicBarEventRing
import Kernel.Proofs.NetRunTx
import Kernel.Proofs.ServiceTailRegisters

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {m : Ram} {ev : ByteArray} {p : Nat}

def eventDst (p : Nat) : Addr := BitVec.ofNat 64 (enaAenqBase + 64 * (p % 16))

theorem eventAddr.dst (p i : Nat) :
    eventAddr p i = eventDst p + BitVec.ofNat 64 i := by
  unfold eventAddr eventDst eventBase
  rw [← BitVec.ofNat_add,Nat.mul_comm 64]
  rfl

theorem EventAt.byte (item : EventAt m p ev) (i : Nat) (hi : i < 64) (ne : i ≠ 4) :
    ramReadByte m (eventDst p + BitVec.ofNat 64 i) = ev[i]! := by
  rw [← eventAddr.dst]
  change (peek m _).getD 0 = _
  rw [item.data i hi ne]
  rfl

theorem EventAt.flags (item : EventAt m p ev) :
    ramReadByte m (eventDst p + 4) = eventOwner p ev := by
  have eq := item.owner
  rw [eventAddr.dst] at eq
  change (peek m (eventDst p + BitVec.ofNat 64 4)).getD 0 = _
  rw [eq]
  rfl

theorem EventAt.group (item : EventAt m p ev) :
    (ramReadU16 m (eventDst p)).toNat = field ev 0 2 := by
  have zero := item.byte 0 (by decide) (by decide)
  rw [show eventDst p + BitVec.ofNat 64 0 = eventDst p from BitVec.add_zero _] at zero
  have one : ramReadByte m (eventDst p + 1) = ev[1]! := item.byte 1 (by decide) (by decide)
  have two : ramReadByte m (eventDst p + 2) = ev[2]! := item.byte 2 (by decide) (by decide)
  have three : ramReadByte m (eventDst p + 3) = ev[3]! := item.byte 3 (by decide) (by decide)
  rw [NetRun.low16,ramReadU32,zero,one,two,three]
  change (word4 (fun i => ev[i]!) 0).toNat % 65536 = _
  rw [Service.Shadow.pack]
  have lo : ev[0]!.toNat < 256 := ev[0]!.toBitVec.isLt
  have hi : ev[1]!.toNat < 256 := ev[1]!.toBitVec.isLt
  change (ev[0]!.toNat + 256 * (ev[1]!.toNat + 256 *
    (ev[2]!.toNat + 256 * ev[3]!.toNat))) % 4294967296 % 65536 =
    ev[0]!.toNat + 256 * (ev[1]!.toNat + 256 * 0)
  omega

private theorem lowBit (m : Ram) (a : Addr) :
    (ramReadU32 m a &&& 1) = 1 ↔ (ramReadByte m a).toNat % 2 = 1 := by
  have eq : (ramReadU32 m a &&& 1).toBitVec =
      ((ramReadByte m a).toBitVec.setWidth 1).setWidth 32 := by
    unfold ramReadU32
    simp only [UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_ofNat,UInt32.toBitVec_and]
    bv_kernel
  rw [← UInt32.toBitVec_inj,eq,← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  change (ramReadByte m a).toNat % 2 % 4294967296 = 1 ↔ _
  omega

theorem EventAt.dataBit (item : EventAt m p ev) :
    (ramReadU32 m (eventDst p + 16) &&& 1) = 1 ↔ field ev 16 4 % 2 = 1 := by
  have data : ramReadByte m (eventDst p + 16) = ev[16]! := item.byte 16 (by decide) (by decide)
  rw [lowBit,data,field]
  omega

theorem EventAt.linkUp (item : EventAt m p ev) (up : Bool)
    (group : ramReadU16 m (eventDst p) = 0)
    (bit : (ramReadU32 m (eventDst p + 16) &&& 1) = 1) :
    eventLink ev up = true := by
  have eq : field ev 0 2 = 0 := item.group.symm.trans (congrArg UInt16.toNat group)
  rw [eventLink,eq,item.dataBit.mp bit]
  rfl

end Kernel.Proofs.Direct.NicBar
