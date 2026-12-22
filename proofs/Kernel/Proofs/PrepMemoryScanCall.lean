import Kernel.Proofs.PrepMemoryScanBounds

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x y : View} {r : PhysRange} {i : Nat} {m : Ram}

def pushedSpan (x : View) : View :=
  ⟨0x20ae70,x.put 4 0x123fee8,x.flags,memStore x.ram 0x123fee8 (0x20aa67#64)⟩

def savedPair (m : Ram) (i : Nat) (r : PhysRange) : Ram :=
  saveSpan (memStore m 0x123fee8 (0x20aa67#64)) 0x123fff0 (spanAddr (4+i)) r

theorem savedPair_top (m : Ram) (hi : i < 4) (r : PhysRange) :
    Frame topFrame m (savedPair m i r) := by
  have push : Frame topFrame m (memStore m 0x123fee8 (0x20aa67#64)) := by
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp _ up
    change p.toNat < 0x123fef0 at up
    unfold topFrame Window at hp
    omega
  refine push.trans ((saveSpan_frame (span_slot hi) _ _ r).mono ?_)
  intro p hp
  have bound := (span_slot hi).2
  unfold topFrame Window at hp
  unfold Untouched Window
  omega

theorem savedPair_bank (h : Bank m) (i : Nat) (r : PhysRange) :
    Bank (savedPair m i r) := by
  unfold savedPair saveSpan
  exact backed_store (backed_store (backed_store (backed_store h _ _) _ _) _ _) _ _

def spanCost (r : PhysRange) := 16 + (Safe.cost r + 2) + 1

theorem SpanArgs.call (h : SpanArgs i r x) (safe : SafeSpan r)
    (pos : 0 < r.size) (hi : i < 4) (bank : Bank x.ram) :
    PrepCert.Cert w l (spanCost r) x (SafeReturn (pushedSpan x) (spanAddr (4+i)) r 0x20aa67) := by
  have addr : x.sp - 8 = 0x123fee8 := congrArg (fun sp : Addr => sp-8) h.regs.sp
  have stack : Stack x.ram := PrepRam.low_backed bank (by decide) (by decide)
  refine PrepCert.Cert.call ip20aa62 0x20ae70 0x20aa67 (by decide +kernel) rfl
    (by unfold inText; decide) h.pc ?_ ?_ ?_
  · rw [addr]
    exact PrepRam.stack_store bank (by decide) (by decide)
  · rw [addr]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  · rw [addr]
    refine safe_span_cost (x := pushedSpan x) w l safe pos (span_slot hi)
      (stack.store 0x123fee8 (0x20aa67#64)) (by unfold inText; decide)
      (word64_at _ _ _) rfl ?_ ?_ ?_ ?_
    · change (Vector.set x.regs 4 (0x123fee8 : Addr))[4] = _
      simp
    · change (Vector.set x.regs 4 (0x123fee8 : Addr))[2] = _
      simpa using h.dx
    · change (Vector.set x.regs 4 (0x123fee8 : Addr))[7] = _
      simpa using h.di
    · change (Vector.set x.regs 4 (0x123fee8 : Addr))[6] = _
      simpa using h.si

structure SpanBack (i : Nat) (r : PhysRange) (x : View) : Prop where
  pc : x.pc = 0x20aa67
  ax : x.regs[0] = 1
  len : x.regs[14].setWidth 32 = spanLen r
  regs : DescRegs i r x

theorem SpanArgs.back (h : SpanArgs i r x)
    (post : SafeReturn (pushedSpan x) (spanAddr (4+i)) r 0x20aa67 y) :
    y.ram = savedPair x.ram i r ∧ SpanBack i r y := by
  have keep : KeepsRegs [0,1,4,6] x.regs y.regs := by
    intro j hj fresh
    apply (post.keep j hj fresh).trans
    change (Vector.set x.regs 4 (0x123fee8 : Addr))[j] = _
    have neq : 4 ≠ j := by simp at fresh; omega
    simp [neq]
  have bp : (pushedSpan x).regs[5] = 0x123fff0 := by
    change (Vector.set x.regs 4 (0x123fee8 : Addr))[5] = _
    simpa using h.regs.bp
  refine ⟨?_,post.pc,post.ax,?_,h.regs.keep (keep.mono (by simp)) post.sp⟩
  · rw [post.mem,bp]
    rfl
  · exact (congrArg (BitVec.setWidth 32) (keep 14 (by decide) (by decide))).trans h.len

end Kernel.Proofs.Direct.PrepMemory
