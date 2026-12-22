import Kernel.Proofs.FsRecoveryPutStack

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {s dest bp bx : Addr} {x : View} {j : Fin 128}

def untag (m : Ram) (j : Fin 128) := memStore m (fileField j 4) 0#32

theorem untag_load (m : Ram) (j : Fin 128) {p : Addr}
    (lo : 0x1220000 ≤ p.toNat) (hi : p.toNat + 8 ≤ 0x1240000) :
    memLoad (untag m j) p 64 = memLoad m p 64 := by
  have := fileField_toNat (i := j.val) (off := 4) (by omega)
  exact load_apart _ (by omega) (by omega) (by omega)

theorem clearKind (pc : x.pc = 0x2022ad) (ptr : x.regs[3] = fileField j 4) :
    Cert 1 x (fun y => y.pc = 0x2022b3 ∧ y.regs = x.regs ∧ y.ram = untag x.ram j) := by
  apply Cert.atPc pc
  slot_step ip2022ad with [Fork.storeImm32,ptr]
  · exact file j (by decide)
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

structure Popped (x : View) (s dest bp bx : Addr) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  bpSaved : y.regs[5] = bp
  bxSaved : y.regs[3] = bx
  keep : KeepsRegs [3,4,5] x.regs y.regs
  ram : y.ram = x.ram

theorem pop (pc : x.pc = 0x2022b3) (sp : x.regs[4] = s-8-8-8) (st : Room s 40)
    (bpWord : memLoad x.ram (s-8) 64 = bp) (bxWord : memLoad x.ram (s-8-8) 64 = bx)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30) :
    Cert 4 x (Popped x s dest bp bx) := by
  have t := Room.next (n := 32) st
  have u := Room.next (n := 24) t
  apply Cert.atPc pc
  slot_step ip2022b3 with [sp,BitVec.sub_add_cancel]
  slot_step ip2022b7 with [BitVec.sub_add_cancel,bxWord]
  · exact u.read
  slot_step ip2022b8 with [BitVec.sub_add_cancel,bpWord]
  · exact t.read
  refine Cert.retTo ip2022b9 dest low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using st.read
  · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg]
  · simp [View.put]
    exact bpWord
  · simp [View.put]
    exact bxWord
  · intro k hk free
    simp at free
    simp (disch := omega) [View.put]

structure Returned (x : View) (s dest bp bx : Addr) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  bpSaved : y.regs[5] = bp
  bxSaved : y.regs[3] = bx
  keep : KeepsRegs [3,4,5] x.regs y.regs
  ram : y.ram = untag x.ram j

theorem epilogue (pc : x.pc = 0x2022ad) (ptr : x.regs[3] = fileField j 4)
    (sp : x.regs[4] = s-8-8-8) (st : Room s 40)
    (bpWord : memLoad x.ram (s-8) 64 = bp) (bxWord : memLoad x.ram (s-8-8) 64 = bx)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30) :
    Cert 5 x (Returned x s dest bp bx j) := by
  have slots := st.three (by decide)
  refine (clearKind pc ptr).bind (m := 4) ?_
  rintro y ⟨ip,regs,ram⟩
  have back (p : Addr) (l : 0x1220000 ≤ p.toNat) (b : p.toNat + 8 ≤ 0x1240000) :
      memLoad y.ram p 64 = memLoad x.ram p 64 := by
    rw [ram]; exact untag_load _ _ l b
  have room := st
  unfold Room at room
  apply (pop ip (by rw [regs]; exact sp) st
    ((back (s-8) (by omega) (by omega)).trans bpWord)
    ((back (s-8-8) (by omega) (by omega)).trans bxWord)
    ((back s (by omega) (by omega)).trans ret) low).weaken
  intro z hz
  exact ⟨hz.pc,hz.sp,hz.bpSaved,hz.bxSaved,by rw [← regs]; exact hz.keep,hz.ram.trans ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
