import Kernel.Proofs.ConsoleRunStatusText
import Kernel.Proofs.ConsoleRunOutput

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a3d6 : Site 0x20a3d6 (Form.lea 0x4b 7 (.sib 14 (some 12) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a3da : Site 0x20a3da (Form.imm32 0xbe 0x20c4de) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3df : Site 0x20a3df (Form.imm32 0xba 16) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {x y : View} {up : Bool}

structure Working (x : View) : Prop where
  sp : x.regs[4] = 0x123fd40
  bp : x.regs[5] = 0x123fe80
  bx : x.regs[3] = 0x123fd40

theorem Working.keep (h : Working x) {cl : List Nat} (keep : KeepsRegs cl x.regs y.regs)
    (hp : 4 ∉ cl) (hb : 5 ∉ cl) (hx : 3 ∉ cl) : Working y :=
  ⟨(keep 4 (by decide) hp).trans h.sp,(keep 5 (by decide) hb).trans h.bp,
    (keep 3 (by decide) hx).trans h.bx⟩

theorem Inserted.working {pc : Addr} {off : Nat} {bs : List UInt8}
    (h : Inserted pc off bs x y) (stack : Working x) : Working y :=
  ⟨h.sp,(h.keep 5 (by decide) (by decide)).trans stack.bp,
    (h.keep 3 (by decide) (by decide)).trans stack.bx⟩

def ending (up : Bool) := statusText up ++ marker

theorem markerArgs (pc : x.pc = 0x20a3d6) (ptr : x.regs[14] = Tx.atByte 203)
    (r12 : x.regs[12] = if up then 61 else 9) :
    NicExec.GuardCert 3 x (Arguments 0x20a3e4 (204+(statusText up).length) 0x20c4de 16 x) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a3d6 with [ptr,r12]
  console_read ip20a3da
  console_read ip20a3df
  refine .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
    cases up <;> rfl
  · simp
  · simp <;> rfl
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem markerChunk (up : Bool) : Chunk 0x20a3e4 0x20a3e9 (204+(statusText up).length)
    0x20c4de marker := by
  cases up
  · exact .endOffline
  · exact .endOnline

structure Marked (up : Bool) (x y : View) : Prop where
  pc : y.pc = 0x20a3e9
  stack : Working y
  lens : Tx.Lengths (204+(ending up).length) y.regs
  piece : Piece 204 (ending up) x.ram y.ram

variable [Kernel.Proofs.NetworkConfig]

theorem finish (pc : x.pc = 0x20a39d) (ptr : x.regs[14] = Tx.atByte 203)
    (off : x.regs[15] = 0xffffffffffffff25)
    (flag : memLoad x.ram 0x62a9d8 32 = if up then 1 else 0)
    (stack : Working x) (im : Immutable x.ram) :
    NicExec.GuardCert ((if up then 317 else 56) + 93) x (Marked up x) := by
  apply (appendStatus pc ptr flag stack.sp im).bind (m := 93)
  intro a h
  have keep := h.keep
  have pos := (keep 14 (by decide) (by decide)).trans ptr
  have rem := (keep 15 (by decide) (by decide)).trans off
  have work : Working a := ⟨h.sp,(keep 5 (by decide) (by decide)).trans stack.bp,
    (keep 3 (by decide) (by decide)).trans stack.bx⟩
  apply (insert (markerChunk up) (markerArgs h.pc pos h.r12) h.sp (h.piece.code im)).weaken
  intro b last
  have got := last.working work
  refine ⟨last.ip,got,⟨got.bx,?_,?_⟩,h.piece.append last.piece rfl⟩
  · rw [last.keep 14 (by decide) (by decide),last.keep 12 (by decide) (by decide),pos,h.r12]
    cases up <;> rfl
  · rw [last.keep 12 (by decide) (by decide),last.keep 15 (by decide) (by decide),h.r12,rem]
    cases up <;> rfl

end Kernel.Proofs.Direct.Console.Report
