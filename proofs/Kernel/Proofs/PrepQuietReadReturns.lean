import Kernel.Proofs.PrepQuietReadStack

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

def eisdir : Addr := 0xffffffffffffffeb

structure Tail (x : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x202686
  sp : y.regs[4] = x.regs[4]
  ax : y.regs[0] = v
  mem : y.ram = x.ram

variable {x y : View} {s ret v : Addr} {n : Nat}

theorem directory (pc : x.pc = 0x202669) : Cert 2 x (Tail x eisdir) := by
  apply Cert.atPc pc
  slot_step ip202669 with []
  refine Cert.jump ip202670 0x202686 (by decide) (by decide) rfl ?_
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp
  · simp [eisdir]

theorem invalid (pc : x.pc = 0x20267f) : Cert 1 x (Tail x ebadf) := by
  apply Cert.atPc pc
  slot_step ip20267f with []
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp
  · simp [ebadf]

theorem length_test (pc : x.pc = 0x2025a9) :
    Cert 2 x (fun y => y.pc = (if x.regs[1] = 0 then 0x202700 else 0x2025b2) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip2025a9 rfl trivial fun sample => ?_
  change Cert 1 ⟨0x2025ac,x.regs,(testSpec (oracleBit sample.oracle)
    x.regs[1] x.regs[1]).store x.flags,x.ram⟩ _
  refine Cert.jcc32 ip2025ac 0x202700 0x2025b2 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]

theorem pipe_zero (pc : x.pc = 0x2025a9) (zero : x.regs[1] = 0) :
    Cert 4 x (Tail x 0) := by
  refine Cert.bind (m := 2) (length_test pc) ?_
  rintro u ⟨ip,regs,mem⟩
  apply Cert.atPc (ip.trans (ite_eq_left zero))
  slot_step ip202700 with []
  refine Cert.jump ip202702 0x202686 (by decide) (by decide) rfl ?_
  refine .done ⟨rfl,?_,?_,mem⟩
  · simp [regs]
  · simp

theorem success (pc : x.pc = 0x2026fb) : Cert 2 x (Tail x x.regs[3]) := by
  apply Cert.atPc pc
  slot_step ip2026fb with []
  refine Cert.jump ip2026fe 0x202686 (by decide) (by decide) rfl ?_
  refine .done ⟨rfl,?_,?_,rfl⟩ <;> simp

theorem return_value (h : Caller s ret x) (sp : y.regs[4] = s)
    (words : Direct.UserCopy.Words (s+8) ret x y.ram) (path : Cert n y (Tail y v)) :
    Cert (n+8) y (fun z => Returned s ret v x z ∧ z.ram = y.ram) := by
  refine Cert.bind path ?_
  intro u a
  have w : Direct.UserCopy.Words (s+8) ret x u.ram := a.mem.symm ▸ words
  refine (finish h a.pc (a.sp.trans sp) w).weaken ?_
  rintro z ⟨back,mem⟩
  rw [a.ax] at back
  exact ⟨back,mem.trans a.mem⟩

theorem early (h : Caller s ret x) (sp : y.regs[4] = s) (mem : y.ram = spill s x)
    (path : Cert n y (Tail y v)) :
    Cert (n+8) y (fun z => Returned s ret v x z ∧ z.ram = spill s x) := by
  refine (return_value h sp (by rw [mem]; exact h.words) path).weaken ?_
  rintro z ⟨back,ram⟩
  exact ⟨back,ram.trans mem⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
