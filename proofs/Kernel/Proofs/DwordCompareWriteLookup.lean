import Kernel.Proofs.DwordCompareWritePipe
import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.FsRecoverySlotFork
import Kernel.Proofs.FsRunEmpty
import Kernel.Proofs.KernelObjects.Ramfs.Invariants

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

local notation "lm" => KernelLinkMap.pinned
variable {x y : View} {i : Fin 16} {d : Fin 32} {v : BitVec 16}

theorem ip20273c : Site 0x20273c (Direct.PrepMap.lea32X 0x44 0 (.base 6 (.d32 0xffffff7f))) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def ebadf : Addr := 0xfffffffffffffff7

structure Bounded (x y : View) : Prop where
  pc : y.pc = if 31 < x.regs[6].toNat then 0x20274a else 0x202734
  ax : y.regs[0] = ebadf
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem checkFd (pc : x.pc = 0x202727) : Cert 3 x (Bounded x) := by
  apply Cert.atPc pc
  slot_step ip202727 with []
  slot_step ip20272e with []
  refine Cert.jcc ip202732 0x20274a 0x202734 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [ebadf],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq]
    rfl
  intro j hj keep
  have ne : 0 ≠ j := fun e => keep (by simp [e])
  simp [ne]

def slotWord (m : Ram) (i : Fin 16) (fd : Fin 32) := memLoad m (fdAddr lm i fd) 16

theorem slotValue (m : Ram) (i : Fin 16) (fd : Fin 32) :
    (slotWord m i fd).toNat = slotNumber m i fd := by
  rw [Linked.slotNumber_eq,Direct.FsRun.linked_slot]
  rfl

structure Fetched (x : View) (v : BitVec 16) (y : View) : Prop where
  pc : y.pc = if 0 < v.toNat ∧ v.toNat ≤ 128 then 0x202756 else 0x20274a
  si : y.regs[6] = v.setWidth 64
  keep : KeepsRegs [6,8] x.regs y.regs
  ram : y.ram = x.ram

theorem bias (n : BitVec 16) :
    ((((n.setWidth 64 + 0xffffffffffffff7f#64).setWidth 32).setWidth 64).setWidth 16) =
      ((n.setWidth 64 - 129).setWidth 32).setWidth 16 := by
  rw [BitVec.sub_eq_add_neg]
  change ((((n.setWidth 64 + 0xffffffffffffff7f#64).setWidth 32).setWidth 64).setWidth 16) =
    ((n.setWidth 64 + 0xffffffffffffff7f#64).setWidth 32).setWidth 16
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem readFd (i : Fin 16) (d : Fin 32) (pc : x.pc = 0x202734)
    (ptr : x.regs[7] = proc lm i) (fd : x.regs[6] = BitVec.ofNat 64 d.val) :
    Cert 4 x (Fetched x (slotWord x.ram i d)) := by
  have read : Inside Inputs (fdAddr lm i d) 2 := by
    have sub := (FsRecovery.Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub.mono fun _ => Workspace.input
  apply Cert.atPc pc
  slot_step ip202734 with [Direct.FsRecovery.Form16.read16,Direct.FsRecovery.Form16.halfword,
    ptr,fd,Direct.FsRecovery.Fork.slot_addr]
  · exact read
  slot_step ip20273c with [Direct.PrepMap.lea32X,leaSpec]
  refine Cert.weaken (WordCompare.write202743 rfl (slotWord x.ram i d) ?_) ?_
  · simpa [slotWord] using bias (slotWord x.ram i d)
  rintro z ⟨ip,regs,ram⟩
  refine ⟨ip,by simp [regs,slotWord],?_,ram⟩
  intro j hj keep
  simp at keep
  simp [regs,Ne.symm keep.1,Ne.symm keep.2]

structure Invalid (x y : View) : Prop where
  pc : y.pc = 0x2028b9
  value : y.regs[0] = ebadf
  keep : KeepsRegs [0,6,8] x.regs y.regs
  ram : y.ram = x.ram

theorem invalid (pc : x.pc = 0x20274a) (ax : x.regs[0] = ebadf) :
    Cert 4 x (Invalid x) := by
  apply Cert.atPc pc
  slot_step ip20274a with []
  slot_step ip20274c with [PrepCert.Form.testBytesX]
  refine Cert.jcc ip20274f 0x202772 0x202751 (by decide) rfl (by decide) rfl ?_
  rw [StatusFlags.ofRFLAGS_store]
  refine Cert.jump ip202751 0x2028b9 (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,by simp [ax],?_,rfl⟩
  intro j hj keep
  have ne : 6 ≠ j := fun e => keep (by simp [e])
  simp [ne]

structure Found (x : View) (n : Nat) (y : View) : Prop where
  pc : y.pc = 0x202772
  ptr : y.regs[14] = Kernel.Proofs.KernelObjects.Ramfs.ofileAddr (n-1)
  keep : KeepsRegs [0,6,8,14] x.regs y.regs
  ram : y.ram = x.ram

theorem validIndex (v : BitVec 16) (pos : 0 < v.toNat) :
    v.setWidth 64 = BitVec.ofNat 64 (v.toNat - 1 + 1) := by
  rw [Nat.sub_add_cancel pos,BitVec.ofNat_toNat]

open Kernel.Proofs.Direct.FsRecovery.Fork (dec_index triple ref_addr)

theorem found (pc : x.pc = 0x202756) (si : x.regs[6] = v.setWidth 64)
    (valid : 0 < v.toNat ∧ v.toNat ≤ 128) : Cert 7 x (Found x v.toNat) := by
  have hj : v.toNat-1 < 128 := by omega
  have idx := si.trans (validIndex v valid.1)
  apply Cert.atPc pc
  slot_step ip202756 with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,idx]
  slot_step ip202758 with [dec_index _ hj,triple]
  slot_step ip20275c with [dec_index _ hj,triple,ref_addr]
  slot_step ip202764 with [PrepCert.Form.immByteX,Direct.PrepParams.byteWrite]
  slot_step ip202767 with []
  slot_step ip202769 with [PrepCert.Form.testBytesX,PrepParams.low_byte]
  refine Cert.jcc32 ip20276c 0x2028b9 0x202772 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,rfl⟩
  · rw [StatusFlags.ofRFLAGS_store]
    rfl
  · change _ = openFileAddr lm (v.toNat-1)
    simp
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.2]

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
