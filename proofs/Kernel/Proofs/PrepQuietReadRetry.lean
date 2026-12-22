import Kernel.Proofs.PrepQuietReadResident

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution

def retrySP (sp : Addr) := sp = 0x123fec8 ∨ sp = 0x123fea8

structure Retried (sp : Addr) (x z : View) : Prop where
  pc : z.pc = 0x20858a
  spAt : z.regs[4] = sp+8
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  stack : Frame (fun q => sp.toNat+8 ≤ q.toNat ∧ q.toNat < 0x1240000) x.ram z.ram

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {i : Fin 16} {sp : Addr} {x z : View}

theorem retry_stack (h : retrySP sp) : Stack (sp-56) := by
  rcases h with rfl|rfl <;> exact ⟨by decide,by decide⟩

theorem retry_entry (h : retrySP sp) (pc : x.pc = 0x202520) (ptr : x.regs[4] = sp)
    (ret : memLoad x.ram sp 64 = 0x20858a) : Caller (sp-56) 0x20858a x := by
  refine ⟨pc,?_,(retry_stack h).area,?_,by decide⟩
  · rw [BitVec.sub_add_cancel,ptr]
  · rw [BitVec.sub_add_cancel,ret]

theorem Retried.of_back (h : retrySP sp) (r : Returned (sp-56) 0x20858a z.regs[0] x z)
    (f : Frame (fun q => sp.toNat+8 ≤ q.toNat ∧ q.toNat < 0x1240000) x.ram z.ram) :
    Retried sp x z := by
  refine ⟨r.pc,r.sp.trans ?_,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,f⟩
  rcases h with rfl|rfl <;> rfl

theorem Post.retry (p : Post i (sp-56) 0x20858a x z) (h : retrySP sp) : Retried sp x z := by
  refine Retried.of_back h p.back (p.untouched.mono ?_)
  intro q hp
  unfold SysRead.untouched stable Window
  rcases h with rfl|rfl <;> simp only [BitVec.reduceSub,BitVec.reduceToNat] at * <;> omega

theorem Retried.keep (r : Retried sp x z) :
    ∀ j : Nat, ∀ hj : j < 32, j ∈ [3,5,12,13,14,15] → z.regs[j] = x.regs[j] := by
  intro j hj hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · exact r.bx
  · exact r.bp
  · exact r.r12
  · exact r.r13
  · exact r.r14
  · exact r.r15

end Kernel.Proofs.Direct.SlotModel.SysRead
