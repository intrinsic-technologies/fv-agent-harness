import Kernel.Proofs.FsRecoveryClearBody

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {d : Fin 32} {execOnly : Bool}
  {s bp bx r14 dest : Addr}

theorem Room.loop (st : Room s 72) : Room (s-8-8-8) 48 :=
  Room.next (n := 48) (Room.next (n := 56) (Room.next (n := 64) st))

structure Entered (x : View) (execOnly : Bool) (i : Fin 16) (s : Addr) (y : View) : Prop where
  pc : y.pc = loopPc execOnly
  sp : y.regs[4] = s-8-8-8
  bp : y.regs[5] = s-8
  ptr : y.regs[3] = proc lm i
  idx : y.regs[14] = 0
  keep : KeepsRegs [3,4,5,14] x.regs y.regs
  ram : y.ram = save3 x.ram s x.regs[5] x.regs[14] x.regs[3]

theorem enter (pc : x.pc = startPc execOnly) (arg : x.regs[7] = proc lm i)
    (sp : x.regs[4] = s) (st : Room s 72) : Cert 7 x (Entered x execOnly i s) := by
  have t := Room.next (n := 64) st
  have u := Room.next (n := 56) t
  cases execOnly
  · apply Cert.atPc (pc := 0x2022c0) pc
    slot_step ip2022c0 with [sp]
    · exact st.save (by decide)
    slot_step ip2022c1 with [sp]
    slot_step ip2022c4 with [sp]
    · exact t.save (by decide)
    slot_step ip2022c6 with [sp]
    · exact u.save (by decide)
    slot_step ip2022c7 with []
    slot_step ip2022ca with [Direct.PrepCert.Form.xor32X]
    refine Cert.jump ip2022cd 0x2022d9 (by decide +kernel) (by decide) rfl ?_
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
    · simp
    · simp
    · simp [arg]
    · simp
    · intro k hk free
      simp at free
      simp (disch := omega)
  · apply Cert.atPc (pc := 0x202310) pc
    slot_step ip202310 with [sp]
    · exact st.save (by decide)
    slot_step ip202311 with [sp]
    slot_step ip202314 with [sp]
    · exact t.save (by decide)
    slot_step ip202316 with [sp]
    · exact u.save (by decide)
    slot_step ip202317 with []
    slot_step ip20231a with [Direct.PrepCert.Form.xor32X]
    refine Cert.jump ip20231d 0x202329 (by decide +kernel) (by decide) rfl ?_
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
    · simp
    · simp
    · simp [arg]
    · simp
    · intro k hk free
      simp at free
      simp (disch := omega)

structure Restored (x : View) (s dest bp r14 bx : Addr) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  bpSaved : y.regs[5] = bp
  idxSaved : y.regs[14] = r14
  bxSaved : y.regs[3] = bx
  keep : KeepsRegs [3,4,5,14] x.regs y.regs
  ram : y.ram = x.ram

theorem leave (pc : x.pc = endPc execOnly) (sp : x.regs[4] = s-8-8-8) (st : Room s 72)
    (bpWord : memLoad x.ram (s-8) 64 = bp) (idxWord : memLoad x.ram (s-8-8) 64 = r14)
    (bxWord : memLoad x.ram (s-8-8-8) 64 = bx) (ret : memLoad x.ram s 64 = dest)
    (low : dest.toNat < 2^30) : Cert 4 x (Restored x s dest bp r14 bx) := by
  have t := Room.next (n := 64) st
  have u := Room.next (n := 56) t
  have v := st.loop
  cases execOnly
  · apply Cert.atPc (pc := 0x202303) pc
    slot_step ip202303 with [sp,BitVec.sub_add_cancel]
    · exact v.read
    slot_step ip202304 with [BitVec.sub_add_cancel]
    · exact u.read
    slot_step ip202306 with [BitVec.sub_add_cancel]
    · exact t.read
    refine Cert.retTo ip202307 dest low rfl ?_ ?_ ?_
    · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using st.read
    · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using ret
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
    · simp [View.put,View.sp,View.reg]
    · simp [View.put]
      exact bpWord
    · simp [View.put]
      exact idxWord
    · simp [View.put]
      exact bxWord
    · intro k hk free
      simp at free
      simp (disch := omega) [View.put]
  · apply Cert.atPc (pc := 0x20235e) pc
    slot_step ip20235e with [sp,BitVec.sub_add_cancel]
    · exact v.read
    slot_step ip20235f with [BitVec.sub_add_cancel]
    · exact u.read
    slot_step ip202361 with [BitVec.sub_add_cancel]
    · exact t.read
    refine Cert.retTo ip202362 dest low rfl ?_ ?_ ?_
    · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using st.read
    · simpa [View.sp,View.reg,BitVec.sub_add_cancel] using ret
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
    · simp [View.put,View.sp,View.reg]
    · simp [View.put]
      exact bpWord
    · simp [View.put]
      exact idxWord
    · simp [View.put]
      exact bxWord
    · intro k hk free
      simp at free
      simp (disch := omega) [View.put]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
