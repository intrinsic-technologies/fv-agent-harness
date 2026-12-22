import Kernel.Proofs.ProcRecoveryCheckBlocks
import Kernel.Proofs.ProcRecoveryStaged

namespace Kernel.Proofs.Direct.ProcRecovery.Check
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s ph size : Addr} {x y : View} {i : Nat} {ok : Bool}

theorem Caller.atRow (hi : i < 16)
    (pc : x.pc = 0x206250) (sp : x.regs[4] = s + 8)
    (arg : x.regs[7] = phAt i) (len : x.regs[6] = size)
    (dst : x.regs[2] = s + 32) (fetch : memLoad x.ram (s+8) 64 = 0x2060cc)
    (low : 0x123fe10 ≤ s.toNat) (high : s.toNat ≤ 0x123fec0) :
    Caller s (phAt i) size x := by
  have pos : (phAt i).toNat = 0x6295c0 + 56 * i := phdr0_toNat_eq hi
  exact ⟨pc,sp,arg,len,dst,fetch,low,high,by omega,by omega⟩

def kept (s : Addr) (p : Addr) :=
  ¬ Window s.toNat 8 p ∧ ¬ Window (s.toNat + 32) 8 p

theorem Post.frame (post : Post s ph x ok y) (h : Caller s ph size x) :
    Frame (kept s) x.ram y.ram := by
  have := h.high
  have dst : (s + 32).toNat = s.toNat + 32 := addr_sum s 32 (by omega)
  have bp : Frame (kept s) x.ram (pushed s x) :=
    Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by omega)
      fun _ kp lo hi => kp.1 ⟨lo,hi⟩
  rw [post.mem]
  cases ok with
  | false => exact bp
  | true =>
    rw [returned,ite_eq_left rfl]
    refine Frame.afterWrite (pushed s x) (s+32) (endVal x.ram ph) bp (by omega) ?_
    intro p kp lo hi
    exact kp.2 ⟨by omega,by omega⟩

theorem Post.success (post : Post s ph x true y) :
    y.regs[0] = 0 ∧ memLoad y.ram (s+32) 64 = endVal x.ram ph := by
  rw [post.mem,returned,ite_eq_left rfl]
  exact ⟨post.val,word64_at (pushed s x) (s+32) (endVal x.ram ph)⟩

end Kernel.Proofs.Direct.ProcRecovery.Check
