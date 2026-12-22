import Kernel.Proofs.ColdGuardRngWriteCopyArgs
import Kernel.Proofs.ColdGuardRngWriteOutside

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Copied (w : InitialWorld) (x : View) (s : Addr) (i k : Nat) (m r : Ram) : Prop where
  bytes : Direct.PrepCopy.Copied m r (copyPa m i x.regs[6] k) (x.regs[2]+bump k) (part x k)
  frame : Frame (Direct.HighCopy.offCall s (copyPa m i x.regs[6] k) (part x k)) m r
  keep : ∀ p, (peek m p).isSome → (peek r p).isSome
  span : PoolSpan w (copyDest m i x.regs[6] k) (copyPa m i x.regs[6] k) (part x k)

structure AfterCopy (w : InitialWorld) (x : View) (s : Addr) (i k : Nat) (m : Ram) (z : View) :
    Prop extends LoopRegs x s k z where
  pc : z.pc = 0x2035be
  count : z.regs[13] = bump (part x k)
  copied : Copied w x s i k m z.ram

variable {w : InitialWorld} {x y z : View} {m r : Ram} {s : Addr} {i k : Nat}

theorem Copied.changed (h : Copied w x s i k m r) : Changed w s i m r := by
  refine Changed.pool ((pool_frame h.span h.frame).mono ?_) h.keep
  intro p hp
  refine ⟨fun hit => hp.1 ?_,hp.2⟩
  unfold Window at hit ⊢
  omega

theorem Copied.records (h : Copied w x s i k m r) (st : Stack s) :
    Frame Records m r := offPool.records st (pool_frame h.span h.frame)

theorem Copied.locals (h : Copied w x s i k m r) (st : Stack s)
    (old : Locals x s i m) : Locals x s i r := by
  have := st.hi
  apply old.frame st
  apply (pool_frame h.span h.frame).mono
  intro p hp
  unfold live Window at hp
  unfold offPool Window HighCopy.PoolLog
  omega

theorem CopyArgs.copied (h : CopyArgs x s i k m y)
    (span : PoolSpan w (copyDest m i x.regs[6] k) (copyPa m i x.regs[6] k) (part x k))
    (cp : HighCopy.WriteCopy s (copyDest m i x.regs[6] k) (copyPa m i x.regs[6] k)
      (x.regs[2]+bump k) (part x k) y z) :
    AfterCopy w x s i k m z := by
  refine ⟨⟨⟨cp.sp.trans h.sp,(cp.regs 5 (by decide) (by decide)).trans h.bp,
    (cp.regs 3 (by decide) (by decide)).trans h.bx,
    (cp.regs 14 (by decide) (by decide)).trans h.r14,?_⟩,
    (cp.regs 12 (by decide) (by decide)).trans h.done,
    (cp.regs 15 (by decide) (by decide)).trans h.limit⟩,cp.pc,
    (cp.regs 13 (by decide) (by decide)).trans h.count,⟨?_,?_,?_,span⟩⟩
  · intro j hj high
    exact (cp.regs j hj (by simp; omega)).trans (h.upper j hj high)
  · have bytes := cp.copied
    rw [h.ram] at bytes
    exact bytes
  · have frame := cp.frame
    rw [h.ram] at frame
    exact frame
  · have keep := cp.keep
    rw [h.ram] at keep
    exact keep

theorem advance (h : AfterCopy w x s i k m y) (st : Stack s) (old : Locals x s i m) :
    Cert 4 y (fun z => Loop x s i (k+part x k) z ∧ Copied w x s i k m z.ram) := by
  apply Cert.atPc h.pc
  slot_step ip2035be with [h.done,h.count,bump_add]
  slot_step ip2035c1 with []
  slot_step ip2035c3 with [Direct.PrepMap.test32]
  refine Cert.jcc32 ip2035c5 0x203771 0x2035cb (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine .done ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl,h.copied.locals st old⟩,h.copied⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simp
  · simpa using h.limit

theorem failed (h : LoopRegs x s k y) (pc : y.pc = 0x2035c3) (err : y.regs[0] = 3) :
    Cert 2 y (fun z => z.pc = 0x203771 ∧ LoopRegs x s k z ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip2035c3 with [Direct.PrepMap.test32,err]
  refine Cert.jcc32 ip2035c5 0x203771 0x2035cb (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  exact .done ⟨rfl,⟨⟨h.sp,h.bp,h.bx,h.r14,h.upper⟩,h.done,h.limit⟩,rfl⟩

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
