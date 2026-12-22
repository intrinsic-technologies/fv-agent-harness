import Kernel.Proofs.FsRecoverySysCloseSites
import Kernel.Proofs.FsRecoveryCloseCall

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Room)
variable {x : View} {s bp dest : Addr} {j : Fin 128} {v : BitVec 16}

def savePair (m : Ram) (s bp : Addr) := saved (saved m s bp) (s-8) 0x202b1d

structure Called (x : View) (s : Addr) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = 0x2021e0
  sp : y.regs[4] = s-8-8
  bp : y.regs[5] = s-8
  arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 j.val
  keep : KeepsRegs [0,4,5,7] x.regs y.regs
  ram : y.ram = savePair x.ram s x.regs[5]

theorem call (pc : x.pc = 0x202b10) (sp : x.regs[4] = s) (st : Room s 56)
    (ax : x.regs[0] = v.setWidth 64) (slot : v.toNat = j.val+1) :
    Cert 5 x (Called x s j) := by
  apply Cert.atPc pc
  slot_step ip202b10 with [sp]
  · exact st.save (by decide)
  slot_step ip202b11 with [sp]
  slot_step ip202b14 with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,ax,
    Close.handle_low,Close.dec_handle slot]
  slot_step ip202b16 with []
  refine Cert.call ip202b18 0x2021e0 0x202b1d (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · exact (Room.next (n := 48) st).save (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

structure Returned (x : View) (s bp dest ax : Addr) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  bpSaved : y.regs[5] = bp
  ax : y.regs[0] = ax
  keep : KeepsRegs [0,4,5] x.regs y.regs
  ram : y.ram = x.ram

theorem restore (pc : x.pc = 0x202b1d) (sp : x.regs[4] = s-8) (st : Room s 56)
    (word : memLoad x.ram (s-8) 64 = bp) (ret : memLoad x.ram s 64 = dest)
    (low : dest.toNat < 2^30) :
    Cert 3 x (Returned x s bp dest 0) := by
  apply Cert.atPc pc
  slot_step ip202b1d with []
  slot_step ip202b1f with [sp,BitVec.sub_add_cancel]
  · exact (Room.next (n := 48) st).read
  refine Cert.retTo ip202b20 dest low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using st.read
  · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg]
  · simp [View.put]
    exact word
  · simp [View.put]
  · intro k hk free
    simp at free
    simp (disch := omega) [View.put]

theorem reject (pc : x.pc = 0x202aef) (sp : x.regs[4] = s) (st : Room s 56)
    (err : x.regs[0] = -9) (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30) :
    Cert 1 x (Returned x s x.regs[5] dest (-9)) := by
  refine Cert.retTo ip202aef dest low pc ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using st.read
  · simpa [View.sp,View.reg,sp] using ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,sp]
  · simp [View.put]
  · simp [View.put,err]
  · intro k hk free
    simp at free
    simp (disch := omega) [View.put]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
