import Kernel.Proofs.ConsoleRunPiece
import Kernel.Proofs.ConsoleRunDigit

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a177 : Site 0x20a177 (Form.store8 1 (.base 5 (.d32 0xfffffed0))) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    Form.store8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a17d : Site 0x20a17d (Form.lea 0x48 7 (.base 5 (.d32 0xfffffed1))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a184 : Site 0x20a184 (Form.imm32 0xbe 0x20c3f0) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a189 : Site 0x20a189 (Form.imm32 0xba 114) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {hv : Bool} {x : View}

structure PlatformArgs (hv : Bool) (x y : View) : Prop where
  pc : y.pc = 0x20a18e
  dst : y.regs[7] = Tx.atByte 17
  src : y.regs[6] = 0x20c3f0
  len : y.regs[2] = bump 114
  keep : KeepsRegs [2,6,7] x.regs y.regs
  piece : Piece 16 [hvDigit hv] x.ram y.ram

theorem platformArgs (ip : x.pc = 0x20a177) (bp : x.regs[5] = 0x123fe80)
    (cl : x.regs[1].setWidth 8 = (hvDigit hv).toBitVec) :
    NicExec.GuardCert 4 x (PlatformArgs hv x) := by
  have addr : x.ea (.base 5 (.d32 0xfffffed0)) 6 = Tx.atByte 16 := by
    change x.regs[5] + _ = _
    rw [bp]; rfl
  refine .issue ip20a177 ip ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (x.ea (.base 5 (.d32 0xfffffed0)) 6) 1
    rw [addr]
    exact write_area.sub 16 1 (by decide)
  · change NicExec.SafeJournal (Write.store (x.ea (.base 5 (.d32 0xfffffed0)) 6)
      (x.regs[1].setWidth 8)).journal
    rw [addr]
    exact .store (by decide) (by decide)
  change NicExec.GuardCert 3 ⟨x.pc+6,x.regs,x.flags,
    memStore x.ram (x.ea (.base 5 (.d32 0xfffffed0)) 6) (x.regs[1].setWidth 8)⟩ _
  rw [ip,addr,cl]
  guard_step ip20a17d with [bp]
  console_read ip20a184
  console_read ip20a189
  refine .done ⟨rfl,?_,?_,?_,?_,Piece.single _ _ (by decide)⟩
  · simp; rfl
  · simp
  · simp; rfl
  · intro j hj ne
    simp at ne
    simp (disch := omega)

structure PlatformPost (hv : Bool) (x y : View) : Prop where
  pc : y.pc = 0x20a193
  sp : y.regs[4] = 0x123fd40
  keep : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  piece : Piece 16 ([hvDigit hv] ++ platform) x.ram y.ram

variable [Kernel.Proofs.NetworkConfig]

theorem platformPart (ip : x.pc = 0x20a162) (ax : x.regs[0] = if hv then 1 else 0)
    (sp : x.regs[4] = 0x123fd40) (bp : x.regs[5] = 0x123fe80) (im : Immutable x.ram) :
    NicExec.GuardCert (7 + (4 + (PrepCopy.Bus.cost platform.length+1))) x (PlatformPost hv x) := by
  refine (digit ip ax).bind (m := 4 + (PrepCopy.Bus.cost platform.length+1)) ?_
  rintro a ⟨pc,cl,keep,ram⟩
  apply (platformArgs pc ((keep 5 (by decide) (by decide)).trans bp) cl).bind
  intro b h
  have rsp := (h.keep 4 (by decide) (by decide)).trans ((keep 4 (by decide) (by decide)).trans sp)
  have part : Piece 16 [hvDigit hv] x.ram b.ram := ram ▸ h.piece
  apply (Chunk.platform.invoke h.pc rsp (part.code im) h.dst h.src h.len).weaken
  intro c out
  exact ⟨out.pc,out.sp,(keep.mono (by simp)).trans
    ((h.keep.mono (by simp)).trans (out.keep.mono (by simp))),part.append out.piece rfl⟩

end Kernel.Proofs.Direct.Console.Report
