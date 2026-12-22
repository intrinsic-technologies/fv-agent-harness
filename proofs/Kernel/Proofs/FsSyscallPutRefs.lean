import Kernel.Proofs.FsSyscallCloseClear
import Kernel.Proofs.FsRecoveryPutRefs

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.FsRecovery.Close.find
registry_journal SlotModel.FsRecovery.Close.shared
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {x : View} {j : Fin 128}

theorem avoid_fileArea {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960) :
    Avoids ReleaseAll (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨k,role⟩ | ⟨q,_,used⟩)
    · have := k.isLt
      unfold Window at hp role
      omega
    · have := q.isLt
      unfold BootRow Window at hp used
      omega

theorem avoid_fileField {n : Nat} {v : BitVec n} (j : Fin 128) {off : Nat}
    (small : off < 24) (bound : off + n/8 ≤ 24) : Avoids ReleaseAll (Write.store (fileField j.val off) v).journal := by
  have := j.isLt
  have eq := fileField_toNat (i := j.val) (off := off) (by omega)
  exact avoid_fileArea (by omega) (by omega)

theorem decrementAvoid {y : View} (h : Found x j y) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 4 y (Dropped x j) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (mark _ _ ip2021f1 rfl unchanged) with [h.row,refs_ea]
  slot_avoid_step (mark _ _ ip2021f9 rfl unchanged) with
    [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,h.count,zext32_low]
  slot_avoid_step (mark _ _ ip2021fb rfl unchanged) with [zext32_low]
  · exact file j (by decide)
  · exact avoid_fileField j (by decide) (by decide)
  refine AvoidCert.jcc (mark _ _ ip2021fd rfl unchanged) 0x202200 0x2021ff
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨dec_branch _ _ _ _,?_,?_,?_⟩
  · simpa using h.row
  · apply (h.keep.mono (d := [0,1,2]) (by intro k hk; simp at hk ⊢; omega)).trans
    intro k hk free
    simp at free
    simp (disch := omega)
  · rw [h.ram]
    rfl

theorem dropRefAvoid (pc : x.pc = 0x2021e0) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 j.val)
    (live : (openFile x.ram j).refs ≠ 0) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 9 x (Dropped x j) :=
  (ReleaseP.ofJournal (U := fun _ => True)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.find pc arg live)).bind
    (k := 4) fun _ h => decrementAvoid h

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
