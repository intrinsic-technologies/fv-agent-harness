import Kernel.Proofs.FsRecoveryPutInode
import Kernel.Proofs.RegistryPCJournal

namespace Kernel.Proofs.Registry.PC.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem high {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x62a9c6) :
    Avoids kept (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Window at hp
    rcases hit with role | files
    · have := role_below role
      omega
    · have := file_bounds files
      omega

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.callInode
    {x : View} {o : BitVec 32} {j : Fin 128} {s : Addr}
    (pc : x.pc = 0x20225b) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hi : o.toNat < 256)
    (sp : x.regs[4] = s) (st : Room s 16) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 x (Called x s o.toNat) := by
  have refs := refsOffset hi
  have ib := inodeAddr_bounds hi
  have prev := (st.inode (by decide)).prev
  have prev' : (s - 8#64).toNat = s.toNat - 8 := prev
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20225b rfl unchanged) with [row,obj_ea,arg]
  · exact (file j (by decide : 8 ≤ 8)).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip202262 rfl unchanged) with [arg,Form.mulImm32,Direct.Form.mul_value]
  slot_avoid_step (mark _ _ ip202269 rfl unchanged) with
    [decMem32,inode_ea,Direct.RandomRun.dec_value]
  · exact refsRoom hi
  · exact Kernel.Proofs.Registry.PC.Journal.high (by omega) (by omega)
  refine AvoidCert.call (mark _ _ ip20226f rfl unchanged) 0x2032e0 0x202274
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact st.save (by decide)
  · apply Kernel.Proofs.Registry.PC.Journal.above <;> simp [sp] <;> omega
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rw [sp]
    rfl

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
