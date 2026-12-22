import Kernel.Proofs.ProcessSetupMkdirCopy
import Kernel.Proofs.ProcessSetupMkdirFinal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x y : View} {s ret : Addr} {m : Ram} {a b : Addr}

structure Root (m : Ram) : Prop where
  secret : memLoad m (nameField 1) 56 = 0x00746572636573
  keyParent : inoParent m 2 = 1
  workId : inoId m 3 = 4
  workLinks : inoNlink m 3 = 1
  workParent : inoParent m 3 = 0
  workName : memLoad m (nameField 3) 40 = 0x006b726f77

theorem packed {bits : Nat} {v : BitVec bits} (h : memLoad m a bits = v)
    (k : Nat) (hk : k < bits/8) : byteA m a k = (storedByte v k).toBitVec := by
  unfold byteA
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  obtain rfl : j = 0 := by omega
  rw [BitVec.add_zero]
  change memByte m (a + BitVec.ofNat 64 k) = _
  rw [← storedByte_memLoad m a (n := bits) k hk,h]
  generalize storedByte v k = u
  simp [storedByte]

def WorkName (m : Ram) (a : Addr) : Prop :=
  ∀ k, k < 5 → byteA m a k = (storedByte 0x006b726f77#40 k).toBitVec

theorem workEq (ha : WorkName m a) (hb : WorkName m b) : ksRes m a b 64 0 = 1 := by
  rw [ksRes,ha 0 (by decide),hb 0 (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
  rw [ksRes,ha 1 (by decide),hb 1 (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
  rw [ksRes,ha 2 (by decide),hb 2 (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
  rw [ksRes,ha 3 (by decide),hb 3 (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
  rw [ksRes,ha 4 (by decide),hb 4 (by decide),ite_eq_right (by decide),ite_eq_left (by decide)]

theorem Root.scan (root : Root m) (nm : WorkName m a) : scanRes m 0 a 255 1 = some 3 := by
  have first : ¬ Matched m 0 a 1 := by
    rintro ⟨_,h⟩
    rw [ksRes,packed root.secret 0 (by decide),nm 0 (by decide),ite_eq_left (by decide)] at h
    contradiction
  have second : ¬ Matched m 0 a 2 := by
    intro h
    exact absurd (root.keyParent.symm.trans h.1.2.2) (by decide)
  have third : Matched m 0 a 3 :=
    ⟨⟨by rw [root.workId]; decide,by rw [root.workLinks]; decide,root.workParent⟩,
      workEq (packed root.workName) nm⟩
  rw [scanRes,ite_eq_right first,ite_eq_right (by decide),scanRes,ite_eq_right second,ite_eq_right (by decide),
    scanRes,ite_eq_left third]

theorem workLookup (E : Env x y s ret 1 9) (root : Root x.ram)
    (bytes : BinBytes y.ram x.regs[2]) :
    scanRes (terminate y.ram x.regs[2] x.regs[9] 1 4) 0 x.regs[9] 255 1 = some 3 := by
  have fr : Frame Inodes x.ram (terminate y.ram x.regs[2] x.regs[9] 1 4) := by
    have lo := E.st.lo
    have nl := E.name.1
    have bl := E.buf.1
    refine (E.copied.frame.mono ?_).trans ((terminate_frame _ _ _ E.name (by decide : 4 ≤ 60)).mono ?_)
    · intro p hp
      unfold OutsideCopy Window
      unfold Inodes Window at hp
      omega
    · intro p hp
      unfold Inodes Window at hp
      unfold Window
      omega
  refine Root.scan ⟨(inodes_load fr (by decide) (by decide)).trans root.secret,
    (inodes_parent fr (by decide)).trans root.keyParent,
    (inodes_id fr (by decide)).trans root.workId,
    (inodes_nlink fr (by decide)).trans root.workLinks,
    (inodes_parent fr (by decide)).trans root.workParent,
    (inodes_load fr (by decide) (by decide)).trans root.workName⟩ ?_
  intro k hk
  unfold byteA
  rcases Nat.lt_or_ge k 4 with lt | ge
  · rw [terminate_byte _ _ _ E.name (by decide) lt,bytes (1+k) (by change _ < 10; omega)]
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  · obtain rfl : k = 4 := by omega
    rw [terminate_zero]
    rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
