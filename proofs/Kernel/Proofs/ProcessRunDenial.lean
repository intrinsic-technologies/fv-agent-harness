import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.Loop
import Kernel.Proofs.BranchNear
import Kernel.Proofs.ProcessRunGetpid

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem ip2013f0 : Site 0x2013f0 (cmpDword (.base 7 (.d32 712)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2013f7 : Site 0x2013f7 (Form.jcc32 4 0x1d7) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201991 : Site 0x201991 (cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip201998 : Site 0x201998 (Form.jcc32 4 0x129) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

def tested (rs : Regs) (fl : Addr) (m : Ram) (cap : BitVec 32) (reject allow : Addr) : View :=
  ⟨if cap = 0 then reject else allow,rs,(cmpSpec cap 0).store fl,m⟩

theorem cap_zero (cap : BitVec 32) :
    condHolds 4 (cmpSpec cap 0) = (cap == 0) := by
  change (cap - 0 == 0) = _
  exact congrArg (fun t : BitVec 32 => t == 0) (BitVec.sub_zero cap)

theorem checkCap {pc jcc : Addr} {d rel : BitVec 32}
    (cmp : Site pc (cmpDword (.base 7 (.d32 d)) 0))
    (je : Site jcc (Form.jcc32 4 rel)) (reject allow : Addr)
    (next : pc + 7 = jcc) (taken : jcc + 6 + rel.signExtend 64 = reject)
    (fall : jcc + 6 = allow) (low : reject.toNat < 2^30)
    (rs : Regs) (fl : Addr) (m : Ram) (a : Addr)
    (address : rs[7] + d.signExtend 64 = a) (safe : Inside Inputs a 4) :
    Cert 2 ⟨pc,rs,fl,m⟩ (· = tested rs fl m (memLoad m a 32) reject allow) := by
  refine Cert.issue cmp rfl ?_ (fun _ => ?_)
  · change Inside Inputs (rs[7] + d.signExtend 64) 4
    rw [address]
    exact safe
  · change Cert 1 ⟨pc+7,rs,(cmpSpec (memLoad m (rs[7]+d.signExtend 64) 32) 0).store fl,m⟩ _
    rw [address,next]
    refine Cert.jcc32 je reject allow taken fall low rfl ?_
    apply Cert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

structure Denied (rs : Regs) (m : Ram) (result : Addr) (x : View) : Prop where
  pc : x.pc = 0x200cae
  sp : x.regs[4] = 0x123ff20
  value : x.regs[0] = result
  keep : KeepsRegs [0,4] rs x.regs
  memory : x.ram = m

variable {s : TraceStates} {k : Nat} {i : Fin 16}

end Kernel.Proofs.Direct.ProcessRun
