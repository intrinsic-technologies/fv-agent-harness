import Kernel.Proofs.ProcessFiles
import Kernel.Proofs.Initial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {m : Ram}

theorem bootByte (hb : Booted pin w e b) (i : Nat) (lt : i < bootSecretKeyLen w) :
    peek b.cpu.external (0x100000000 + BitVec.ofNat 64 i) = some (baByte (w.payload 3) i) := by
  obtain ⟨_,_,_,hm⟩ := (entry hb).memory
  have limit := (key_length (w := w) hb.1).2.1
  have pa : (0x100000000 + BitVec.ofNat 64 i).toNat = 0x100000000 + i :=
    addr_sum _ _ (by change 0x100000000 + i < _; omega)
  rw [hm,installed,payload_install hb.1,peek_put _ _ _ _ _ (by omega),ite_eq_right (by omega),
    peek_put _ _ _ _ _ (by omega),ite_eq_left (by omega),pa,Nat.add_sub_cancel_left]

theorem keyByte (hb : Booted pin w e b) (key : FsRun.Protected w m)
    (intact : ∀ p, w.inPayload 3 p → peek m p = peek b.cpu.external p)
    (i : Nat) (lt : i < bootSecretKeyLen w) :
    byte m 2 i = baByte (w.payload 3) i := by
  have limit := (key_length (w := w) hb.1).2.1
  have idx : i / 4096 < 2048 := by omega
  have used : i / 4096 < FsRun.keyPages w := by unfold FsRun.keyPages; omega
  have blk := block_read m 2 idx
  change _ = (inoBlk m 2 (i / 4096)).toNat at blk
  rw [key.key_blk _ idx,ite_eq_left used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at blk
  have pa : (0x100000000 + BitVec.ofNat 64 i).toNat = 0x100000000 + i :=
    addr_sum _ _ (by change 0x100000000 + i < _; omega)
  have secret := (payload_iff (w := w) hb.1 3 (0x100000000 + BitVec.ofNat 64 i)).mpr
    ⟨rfl,by omega,by omega⟩
  have place : i / 4096 * 4096 + i % 4096 = i := by omega
  simp only [byte,blk,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel,place]
  change (peek m (0x100000000 + BitVec.ofNat 64 i)).getD 0 = _
  rw [intact _ secret,bootByte hb i lt]
  rfl

theorem keyContents (hb : Booted pin w e b) (key : FsRun.Protected w m)
    (intact : ∀ p, w.inPayload 3 p → peek m p = peek b.cpu.external p) :
    contents m 2 = (w.payload 3).data.toList := by
  have limit := (key_length (w := w) hb.1).2.1
  have len : size m 2 = bootSecretKeyLen w := by
    rw [size_read]
    change (inoSize m 2).toNat = _
    rw [key.key_size,bump,addr_nat (by omega)]
  apply List.ext_getElem
  · rw [contents,List.length_ofFn,Array.length_toList,len,(key_length (w := w) hb.1).1]
    rfl
  intro i hi _
  rw [contents,List.length_ofFn,len] at hi
  have lt := hi
  rw [(key_length (w := w) hb.1).1] at lt
  simp only [contents,List.getElem_ofFn,Array.getElem_toList]
  rw [keyByte hb key intact i hi,baByte,dite_eq_left lt]
  rfl

end Kernel.Proofs.Direct.ProcessFiles
