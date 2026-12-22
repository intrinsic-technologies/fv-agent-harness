import Kernel.Proofs.DwordCompareOnline

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {x : View} {a ret : Addr} {r : Regs}

theorem txOfflineExit (pc : x.pc = 0x2095b1) (sp : x.regs[4] = a) (area : Area a 32)
    (target : ret.toNat < 2^30) (saved : TxSaved r a ret x.ram) :
    Cert 5 x (TxRestored r (a+32) ret ⟨0x2095b8,Vector.set x.regs 0 eio,x.flags,x.ram⟩) := by
  apply Cert.atPc pc
  refine Cert.issue ip2095b1 rfl trivial fun _ => ?_
  exact txExit (x := ⟨0x2095b8,Vector.set x.regs 0 eio,x.flags,x.ram⟩)
    rfl (by simp [sp]) area target saved

theorem txOffline (pc : x.pc = 0x2094b0) (h : NetCall x) (down : memLoad x.ram 0x62a9d8 32 = 0) :
    Cert 13 x (Direct.ProcessRun.Denied x.regs (txStack x 0x123ff00) eio) := by
  have first := txCheck pc h
  rw [ite_eq_left down] at first
  apply Cert.bind (m := 5) first
  intro y p
  apply Cert.weaken (txOfflineExit p.pc p.sp txArea (by decide) p.saved)
  intro z q
  refine ⟨q.pc,q.sp,?_,?_,q.ram.trans p.ram⟩
  · simpa using q.value
  · intro j hj keep
    by_cases bx : j = 3
    · subst j
      exact q.bx
    by_cases bp : j = 5
    · subst j
      exact q.bp
    simp at keep
    rw [q.keep j hj (by simp [bx,keep.2,bp])]
    simp [Ne.symm keep.1,p.keep j hj (by simp [keep.2,bp])]

theorem rxOffline (pc : RxEntry x) (h : NetCall x) (down : memLoad x.ram 0x62a9d8 32 = 0) :
    Cert 8 x (Direct.ProcessRun.Denied x.regs x.ram eio) := by
  apply Cert.bind (m := 1) (rxCheck pc h)
  rintro y ⟨ip,regs,mem⟩
  rw [ite_eq_left down] at ip
  have sp : y.sp = 0x123ff18 := by
    change y.regs[4] = _
    simp [regs,h.sp]
  refine Cert.retTo ip2097fc 0x200cae (by decide) ip ?_ ?_ (.done ?_)
  · rw [sp]
    direct_bounds
  · rw [mem,sp,h.fetch]
  · refine ⟨rfl,by simp [View.put,sp],by simp [View.put,regs],?_,mem⟩
    intro j hj keep
    simp at keep
    simp [View.put,regs,Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.SlotModel.DwordCompare
