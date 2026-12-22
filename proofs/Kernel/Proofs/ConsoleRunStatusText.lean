import Kernel.Proofs.ConsoleRunBridges
import Kernel.Proofs.ConsoleRunSelect
import Kernel.Proofs.BranchJump
import Kernel.Proofs.RegisterExtra

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a39d : Site 0x20a39d (Form.lea 0x49 7 (.base 14 (.d8 1))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a3a1 : Site 0x20a3a1 (ProcessRun.cmpDword (.rip 0x420630) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3a8 : Site 0x20a3a8 (Form.jcc 4 0x17) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3aa : Site 0x20a3aa (Form.imm32 0xbe 0x20c4a1) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3af : Site 0x20a3af (Form.imm32 0xba 60) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3b9 : Site 0x20a3b9 (Form.imm32X 0x41 0xbc 61) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a3bf : Site 0x20a3bf (Form.jmp8 0x15) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3c1 : Site 0x20a3c1 (Form.imm32 0xbe 0x20c498) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3c6 : Site 0x20a3c6 (Form.imm32 0xba 8) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3d0 : Site 0x20a3d0 (Form.imm32X 0x41 0xbc 9) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {x : View} {up : Bool}

def statusText (up : Bool) := if up then enabled else disabled

theorem statusBranch (pc : x.pc = 0x20a39d) (ptr : x.regs[14] = Tx.atByte 203)
    (flag : memLoad x.ram 0x62a9d8 32 = if up then 1 else 0) :
    NicExec.GuardCert 3 x (fun y => y.pc = (if up then 0x20a3aa else 0x20a3c1) ∧
      y.regs[7] = Tx.atByte 204 ∧ KeepsRegs [7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a39d with [ptr]
  refine NicExec.GuardCert.cmpRipZero (a := 0x62a9d8) (next := 0x20a3a8) ip20a3a1
    (by decide +kernel) (by decide) rfl (by direct_guard []) ?_
  refine NicExec.GuardCert.jcc ip20a3a8 0x20a3c1 0x20a3aa (by decide +kernel)
    (by decide) (by decide) rfl ?_
  refine .done ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,flag]
    cases up <;> rfl
  · simp <;> rfl
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem statusArgs (pc : x.pc = 0x20a39d) (ptr : x.regs[14] = Tx.atByte 203)
    (flag : memLoad x.ram 0x62a9d8 32 = if up then 1 else 0) :
    NicExec.GuardCert 5 x (Arguments (if up then 0x20a3b4 else 0x20a3cb)
      204 (if up then 0x20c4a1 else 0x20c498) (statusText up).length x) := by
  apply (statusBranch pc ptr flag).bind (m := 2)
  rintro a ⟨ip,di,keep,ram⟩
  apply NicExec.GuardCert.atPc ip
  cases up
  · console_read ip20a3c1
    console_read ip20a3c6
    refine .done ⟨rfl,?_,?_,?_,?_,ram⟩
    · simpa using di
    · simp
    · simp <;> rfl
    · intro j hj ne
      simp at ne
      simp (disch := omega)
      exact keep j hj (by simp; omega)
  · console_read ip20a3aa
    console_read ip20a3af
    refine .done ⟨rfl,?_,?_,?_,?_,ram⟩
    · simpa using di
    · simp
    · simp <;> rfl
    · intro j hj ne
      simp at ne
      simp (disch := omega)
      exact keep j hj (by simp; omega)

structure StatusDone (up : Bool) (x y : View) : Prop where
  pc : y.pc = 0x20a3d6
  sp : y.regs[4] = 0x123fd40
  r12 : y.regs[12] = if up then 61 else 9
  keep : KeepsRegs [0,1,2,4,6,7,12] x.regs y.regs
  piece : Piece 204 (statusText up) x.ram y.ram

variable [Kernel.Proofs.NetworkConfig]

theorem appendStatus (pc : x.pc = 0x20a39d) (ptr : x.regs[14] = Tx.atByte 203)
    (flag : memLoad x.ram 0x62a9d8 32 = if up then 1 else 0)
    (sp : x.regs[4] = 0x123fd40) (im : Immutable x.ram) :
    NicExec.GuardCert (if up then 317 else 56) x (StatusDone up x) := by
  have args := statusArgs pc ptr flag
  cases up
  · apply (insert Chunk.offline args sp im).bind (m := 1)
    intro a h
    apply NicExec.GuardCert.atPc h.ip
    guard_step ip20a3d0 with [Form.imm32X]
    refine .done ⟨rfl,?_,?_,?_,h.piece⟩
    · simpa using h.sp
    · simp
    · intro j hj ne
      simp at ne
      simp (disch := omega)
      exact h.keep j hj (by simp; omega)
  · apply (insert Chunk.online args sp im).bind (m := 2)
    intro a h
    apply NicExec.GuardCert.atPc h.ip
    guard_step ip20a3b9 with [Form.imm32X]
    refine .issue ip20a3bf rfl ?_ (fun _ => .nil) (fun _ => ?_)
    · change (0x20a3d6#64).toNat < 2^30
      decide
    change NicExec.GuardCert 0 ⟨0x20a3d6,Vector.set a.regs 12 61,a.flags,a.ram⟩ _
    refine .done ⟨rfl,?_,?_,?_,h.piece⟩
    · simpa using h.sp
    · simp
    · intro j hj ne
      simp at ne
      simp (disch := omega)
      exact h.keep j hj (by simp; omega)

end Kernel.Proofs.Direct.Console.Report
