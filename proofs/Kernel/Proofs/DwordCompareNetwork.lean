import Kernel.Proofs.DwordCompareShared
import Kernel.Proofs.ProcessRunDenial
import Kernel.Proofs.Guard

namespace Kernel.Proofs.Direct.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip2094bd : Site 0x2094bd (Form.jcc32 4 0xe5) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2094ca : Site 0x2094ca (Form.jcc32 4 0xe1) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2096d7 : Site 0x2096d7 (Form.jcc32 4 0x118) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2096eb : Site 0x2096eb (Form.jcc32 4 0x10b) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem capInput (i : Fin 16) : Inside Inputs (ProcessRun.fieldAddr i 704) 4 :=
  (ProcessRun.field_workspace i (by decide)).mono fun _ => .inl

theorem txCap (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = ProcessRun.entryAddr i) :
    Cert 2 ⟨0x2094b6,rs,fl,m⟩
      (· = ProcessRun.tested rs fl m (memLoad m (ProcessRun.fieldAddr i 704) 32)
        0x2095a8 0x2094c3) :=
  ProcessRun.checkCap ip2094b6 ip2094bd _ _ rfl (by decide +kernel) rfl (by decide)
    rs fl m _ (by rw [caller]; rfl) (capInput i)

theorem rxCap (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = ProcessRun.entryAddr i) :
    Cert 2 ⟨0x2096d0,rs,fl,m⟩
      (· = ProcessRun.tested rs fl m (memLoad m (ProcessRun.fieldAddr i 704) 32)
        0x2097f5 0x2096dd) :=
  ProcessRun.checkCap ip2096d0 ip2096d7 _ _ rfl (by decide +kernel) rfl (by decide)
    rs fl m _ (by rw [caller]; rfl) (capInput i)

theorem online {pc jcc : Addr} {d rel : BitVec 32}
    (cmp : Site pc (ProcessRun.cmpDword (.rip d) 0))
    (je : Site jcc (Form.jcc32 4 rel)) (reject allow : Addr)
    (next : pc + 7 = jcc) (addr : pc + 7 + d.signExtend 64 = 0x62a9d8)
    (taken : jcc + 6 + rel.signExtend 64 = reject) (fall : jcc + 6 = allow)
    (low : reject.toNat < 2^30) (rs : Regs) (fl : Addr) (m : Ram) :
    Cert 2 ⟨pc,rs,fl,m⟩
      (· = ProcessRun.tested rs fl m (memLoad m 0x62a9d8 32) reject allow) := by
  refine Cert.issue cmp rfl ?_ fun _ => ?_
  · change Inside Inputs (pc + 7 + d.signExtend 64) 4
    rw [addr]
    direct_bounds
  · change Cert 1 ⟨pc+7,rs,(cmpSpec (memLoad m (pc+7+d.signExtend 64) 32) 0).store fl,m⟩ _
    rw [addr,next]
    refine Cert.jcc32 je reject allow taken fall low rfl ?_
    apply Cert.done
    simp only [StatusFlags.ofRFLAGS_store,ProcessRun.cap_zero,beq_iff_eq,ProcessRun.tested]

theorem txOnline (rs : Regs) (fl : Addr) (m : Ram) :
    Cert 2 ⟨0x2094c3,rs,fl,m⟩
      (· = ProcessRun.tested rs fl m (memLoad m 0x62a9d8 32) 0x2095b1 0x2094d0) :=
  online ip2094c3 ip2094ca _ _ rfl (by decide +kernel) (by decide +kernel) rfl (by decide)
    rs fl m

theorem rxOnline (rs : Regs) (fl : Addr) (m : Ram) :
    Cert 2 ⟨0x2096e4,rs,fl,m⟩
      (· = ProcessRun.tested rs fl m (memLoad m 0x62a9d8 32) 0x2097fc 0x2096f1) :=
  online ip2096e4 ip2096eb _ _ rfl (by decide +kernel) (by decide +kernel) rfl (by decide)
    rs fl m

end Kernel.Proofs.Direct.DwordCompare
