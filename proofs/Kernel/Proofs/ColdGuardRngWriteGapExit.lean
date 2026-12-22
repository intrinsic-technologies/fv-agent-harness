import Kernel.Proofs.ColdGuardRngWriteGapArgs
import Kernel.Proofs.ColdGuardRngWritePath

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def NeedsFill (x : View) (i : Nat) : Prop :=
  fileEnd x i < x.regs[6].toNat ∧ fileEnd x i%4096 ≠ 0 ∧ finalBlock x i ≠ 0

def offPool (w : InitialWorld) (s : Addr) (n : Nat) (p : Addr) :=
  ¬ Window s.toNat n p ∧ ¬ HighCopy.PoolLog w p 0

structure GapExit (w : InitialWorld) (x : View) (s : Addr) (i : Nat) (y : View) : Prop
    extends GapRegs x s y where
  pc : y.pc = 0x20353f
  frame : Frame (offPool w s 16) (initial s x i) y.ram
  keep : ∀ p, (peek (initial s x i) p).isSome → (peek y.ram p).isSome
  filled : NeedsFill x i → Bytes y.ram (fillPa x i).toNat (fillSize x i) (fun _ => 0)

variable {x y z : View} {s d dst : Addr} {i n : Nat} {w : InitialWorld} {m r : Ram}

theorem pool_frame (span : PoolSpan w dst d n) (f : Frame (Direct.HighCopy.offCall s d n) m r) :
    Frame (offPool w s 16) m r := by
  apply f.mono
  intro p hp
  refine ⟨fun hit => hp.2 ?_,hp.1⟩
  have := span.start
  have := span.stop
  unfold Window at hit
  unfold HighCopy.PoolLog
  omega

theorem GapExit.skip (h : GapRegs x s y) (pc : y.pc = 0x20353f)
    (mem : y.ram = initial s x i) (no : ¬ NeedsFill x i) : GapExit w x s i y := by
  refine ⟨h,pc,?_,?_,fun yes => absurd yes no⟩
  · rw [mem]; exact Frame.refl _
  · rw [mem]; exact fun _ hp => hp

theorem GapExit.called (h : FillArgs x s i y) (span : PoolSpan w (fillDest x i)
    (fillPa x i) (fillSize x i))
    (fill : HighCopy.WriteFill s (fillDest x i) (fillPa x i) (fillSize x i) y z) :
    GapExit w x s i z := by
  refine ⟨⟨fill.sp.trans h.sp, (fill.regs 5 (by decide) (by decide)).trans h.bp,
    (fill.regs 3 (by decide) (by decide)).trans h.bx,
    (fill.regs 14 (by decide) (by decide)).trans h.r14, ?_⟩,fill.pc,?_,?_,fun _ => fill.filled⟩
  · intro j hj high
    exact (fill.regs j hj (by simp; omega)).trans (h.upper j hj high)
  · rw [← h.ram]; exact pool_frame span fill.frame
  · rw [← h.ram]; exact fill.keep

theorem GapExit.outside (h : GapExit w x s i y) (st : Stack s) :
    Frame (offPool w s 136) x.ram y.ram := by
  refine Frame.trans ((initial_frame x i st).mono fun _ hp => hp.1) (h.frame.mono ?_)
  intro p hp
  refine ⟨fun hit => hp.1 ?_,hp.2⟩
  unfold Window at hit ⊢
  omega

theorem GapExit.backed (h : GapExit w x s i y) :
    ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome :=
  fun p hp => h.keep p (initial_keep x i s p hp)

theorem offPool.records (st : Stack s) (f : Frame (offPool w s n) m r) :
    Frame Records m r := by
  have := st.lo
  apply f.mono
  intro p hp
  unfold Records at hp
  unfold offPool Window HighCopy.PoolLog
  omega

theorem GapExit.state (h : GapExit w x s i y) (st : Stack s) (old : State w x.ram) :
    State w y.ram := old.frame (offPool.records st (h.outside st)) h.backed

theorem GapExit.locals (h : GapExit w x s i y) (st : Stack s) :
    Frame (Window (s.toNat+16) 128) (initial s x i) y.ram := by
  have := st.hi
  apply h.frame.mono
  intro p hp
  unfold Window at hp
  unfold offPool Window HighCopy.PoolLog
  omega

theorem GapExit.base (h : GapExit w x s i y) (st : Stack s) :
    memLoad y.ram (s+80) 64 = bump (8296*i) := by
  have lo := st.lo
  have hi := st.hi
  refine Eq.trans ((h.locals st).load ?_) (word64_at _ _ _)
  exact Inside.plus (k := 80) (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩

theorem GapExit.buffer (h : GapExit w x s i y) (st : Stack s) :
    memLoad y.ram (s+32) 64 = x.regs[2] := by
  have lo := st.lo
  have hi := st.hi
  rw [(h.locals st).load (n := 64) (a := s+32)
    (Inside.plus (k := 32) (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩)]
  unfold initial
  rw [read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega),saved_buffer]

theorem GapExit.words (h : GapExit w x s i y) (st : Stack s)
    (ret : memLoad x.ram (s+136) 64 = 0x20283e) : Words x s y.ram := by
  have hi := st.hi
  apply (st.words ret).frame st
  refine Frame.trans ?_ ((h.locals st).mono ?_)
  · unfold initial
    refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
    · simp [BitVec.toNat_add]; omega
    · simp [Window,BitVec.toNat_add]; intros; omega
  · intro p hp
    unfold Window at hp ⊢
    omega

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
