import Kernel.Proofs.HighCopyIngressNetRxFilterSites
import Kernel.Proofs.HighCopyIngressNetRxValidate
import Kernel.Proofs.IngressRunAnswer
import Kernel.Proofs.RunServiceCopy

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Direct.RunService (Ends source bufBase)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {P : Addr → Prop} {S : Addr → Form → Prop} {x y : View} {c : RxCompletion}

def completeBit (word : Addr) : Bool := ((~~~(word.setWidth 32)) &&& 0x0c000000 == 0)

structure Flagged (c : RxCompletion) (x y : View) : Prop where
  pc : y.pc = 0x20979c
  flag : ∃ whole : Bool, (whole = true ↔ Ends c) ∧ y.regs[15] = if whole then 1 else 0
  keep : KeepsRegs [0,15] x.regs y.regs
  ram : y.ram = x.ram

theorem flagEnds (stamp : RxStamp S) (ip : x.pc = 0x20978e)
    (status : (~~~(x.regs[0].setWidth 32)) &&& 0x0c000000 = 0 ↔ Ends c) :
    AvoidCert P S 4 x (Flagged c x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (stamp _ _ ip20978e rfl (fun _ => rfl) rfl) with [Direct.PrepMap.not32]
  slot_avoid_step (stamp _ _ ip209790 rfl (fun _ => rfl) rfl) with [Direct.PrepCert.Form.xor32X]
  slot_avoid_step (stamp _ _ ip209793 rfl (fun _ => rfl) rfl) with [Direct.PrepPci.testEax]
  slot_avoid_step (stamp _ _ ip209798 rfl (fun _ => rfl) rfl) with
    [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  refine ⟨rfl,⟨completeBit x.regs[0],?_,?_⟩,?_,rfl⟩
  · simpa only [completeBit,beq_iff_eq] using status
  · simp only [Vector.getElem_set,↓reduceIte]
    exact Direct.IngressFilter.zeroByte (completeBit x.regs[0])
  · intro j hj away
    simp at away
    simp [Ne.symm away.1,Ne.symm away.2]

theorem payloadAddress (small : c.id < 32) :
    (((bump c.id).setWidth 32 <<< 11).setWidth 64 + bump c.metadata.offset.toNat) +
      0x1610000#64 = source c := by
  have scaled : ((bump c.id).setWidth 32 <<< 11).setWidth 64 = bump (2048 * c.id) := by
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  rw [scaled]
  change _ + bump 0x1610000 = bump (0x1610000 + 2048 * c.id + c.metadata.offset.toNat)
  rw [bump_add,bump_add]
  congr 1
  omega

structure FilterArgs (c : RxCompletion) (x y : View) : Prop where
  pc : y.pc = 0x2097b8
  data : y.regs[6] = source c
  config : y.regs[7] = 0x62a9c0
  len : y.regs[2] = bump c.len
  r12 : y.regs[12] = source c
  keep : KeepsRegs [0,2,6,7,12] x.regs y.regs
  ram : y.ram = x.ram

theorem filterArgs (stamp : RxStamp S) (ip : x.pc = 0x20979c)
    (id : x.regs[14] = bump c.id) (len : x.regs[3] = bump c.len)
    (off : x.regs[1] = bump c.metadata.offset.toNat) (small : c.id < 32) :
    AvoidCert P S 7 x (FilterArgs c x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (stamp _ _ ip20979c rfl (fun _ => rfl) rfl) with [Direct.PrepCert.Form.move32X,id]
  slot_avoid_step (stamp _ _ ip20979f rfl (fun _ => rfl) rfl) with [Direct.PrepPci.shl32]
  slot_avoid_step (stamp _ _ ip2097a2 rfl (fun _ => rfl) rfl) with [off,leaSpec]
  slot_avoid_step (stamp _ _ ip2097a6 rfl (fun _ => rfl) rfl) with []
  slot_avoid_step (stamp _ _ ip2097ad rfl (fun _ => rfl) rfl) with []
  slot_avoid_step (stamp _ _ ip2097b2 rfl (fun _ => rfl) rfl) with []
  slot_avoid_step (stamp _ _ ip2097b5 rfl (fun _ => rfl) rfl) with [len]
  apply AvoidCert.done
  refine ⟨rfl,?_,by simp,by simp,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,↓reduceIte]
    exact payloadAddress small
  · simp only [Vector.getElem_set,↓reduceIte]
    exact payloadAddress small
  · intro j hj away
    simp at away
    simp [Ne.symm away.1,Ne.symm away.2.1,Ne.symm away.2.2.1,
      Ne.symm away.2.2.2.1,Ne.symm away.2.2.2.2]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
