import Kernel.Proofs.RngStack

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Post (rs : Regs) (m : Ram) (seed : Seed) (x : View) : Prop where
  pc : x.pc = 0x208013
  count : x.regs[0] = 32
  last : x.regs[1] = (dword m 7).setWidth 64
  key : x.regs[3] = rs[7]
  sp : x.regs[4] = 0x123ffe0
  bp : x.regs[5] = 0x123fff0
  ptr : x.regs[7] = 0x801000
  rest : passthrough rs x.regs
  flags : x.flags = 0x46
  seedBytes : Bytes x.ram 0x629940 32 seed
  counter : Bytes x.ram 0x629960 8 (fun _ => 0)
  frame : Frame OutsideState (stack m rs) x.ram

variable {m : Ram} {rs : Regs} {seed : Seed} {x : View}

theorem Post.unchanged (h : Post rs m seed x) : Frame Untouched m x.ram :=
  ((stack_frame m rs).mono fun _ p => p.1).trans (h.frame.mono fun _ p => p.2)

theorem reset (rs : Regs) (m : Ram) (fl : Addr) {n : Nat} {Q}
    (cont : Cert n ⟨0x2067ce,rs,fl,resetCounter m⟩ Q) :
    Cert (n+1) ⟨0x2067c3,rs,fl,m⟩ Q := by
  rng_reset []
  exact cont

theorem restore (rs : Regs) (m : Ram) (fl : Addr) (sp : rs[4] = 0x123ffd0)
    (bp : memLoad m 0x123ffd0 64 = 0x123fff0) (ret : memLoad m 0x123ffd8 64 = 0x208013)
    {Q : View → Prop}
    (cont : Q ⟨0x208013,Vector.set (Vector.set (Vector.set rs 4 0x123ffd8) 5 0x123fff0)
      4 0x123ffe0,fl,m⟩) : Cert 2 ⟨0x2067ce,rs,fl,m⟩ Q := by
  rng_restore [sp]
  apply Cert.done
  rw [sp]
  change Q ⟨memLoad m 0x123ffd8 64,Vector.set (Vector.set (Vector.set rs 4 0x123ffd8)
    5 (memLoad m 0x123ffd0 64)) 4 0x123ffe0,fl,m⟩
  rw [ret,bp]
  exact cont

theorem epilogue (h : Loop rs (stack m rs) seed 8 x) : Cert 3 x (Post rs m seed) := by
  have sp := h.sp
  have ip : x.pc = 0x2067c3 := h.pc
  obtain ⟨bp,ret⟩ := saved_words h
  have start : (⟨0x2067c3,x.regs,x.flags,x.ram⟩ : View) = x := by rw [← ip]
  rw [← start]
  apply reset
  apply restore _ _ _ sp bp ret
  refine ⟨rfl,?_,?_,?_,by simp,by simp,?_,?_,h.final rfl,output_bytes h,store_zero_bytes _ 0x629960,
    state_frame h⟩
  · simp; exact h.index
  · simpa [stack_dword] using h.last 7 rfl
  · simpa using h.key
  · simpa using h.ptr
  · intro j hj a b c d e f
    simp [Ne.symm d,Ne.symm e]
    exact h.rest j hj a b c d e f

theorem certificate (rs : Regs) (m : Ram) (sp : rs[4] = 0x123fff8) (s : seeded seed m) :
    Cert 54 ⟨0x208000,rs,2,m⟩ (Post rs m seed) := by
  apply Cert.bind (m := 43) (prologue rs m sp)
  intro y entry
  have start := Loop.start entry (stack_seed rs s)
  exact (Loop.run 8 rfl start).bind (m := 3) fun _ => epilogue

end Kernel.Proofs.Direct.Rng
