import Kernel.Proofs.UserAllocRunBrkRound
import Kernel.Proofs.UserAllocRunBrkReturn

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat)
open Kernel.Proofs.Direct.UserAlloc (brkCur brkStart BrkBounds kept)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Prepared (s : Fin 16) (x : View) (m : Ram) : Prop where
  saves : Frame (Window 0x123fee8 56) (stack x) m
  frame : Frame (kept s) x.ram m
  image : UserState.Image x.ram → UserState.Image m

structure Commit (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20116f
  sp : y.regs[4] = 0x123fee0
  proc : y.regs[3] = entryAddr s
  arg : y.regs[6] = x.regs[6]
  mem : Prepared s x y.ram

variable {s : Fin 16} {x y : View} {m n : Ram}

theorem start_eq (fr : Frame (kept s) m n) : brkStart n s = brkStart m s := by
  have pos := field_nat s (off := 0x2e8) (by decide)
  apply fr.load
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  apply kept.low s (by omega)
  unfold Window
  omega

theorem Prepared.write (h : Prepared s x m) (b : BrkBounds x.ram s) (ok : allowed s x) :
    Result s x x.regs[6] (memStore m (fieldAddr s 0x2f0) x.regs[6]) := by
  have pos := field_nat s (off := 0x2f0) (by decide)
  have fr : Frame (kept s) x.ram (memStore m (fieldAddr s 0x2f0) x.regs[6]) := by
    refine Frame.afterWrite _ _ _ h.frame (by omega) ?_
    intro p hp lo hi
    apply hp.2.1
    unfold Window
    omega
  have start := start_eq fr
  have cur : brkCur (memStore m (fieldAddr s 0x2f0) x.regs[6]) s = x.regs[6] := word64_at _ _ _
  refine ⟨fr,?_,⟨by rw [start]; exact b.lo,by rw [start,cur]; exact ok.1,
    by rw [cur]; exact ok.2⟩,start,cur⟩
  intro img
  apply (h.image img).frame
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  omega

theorem Prepared.words (h : Prepared s x m) :
    Frame (Window 0x123fee8 56) (stack x) (memStore m (fieldAddr s 0x2f0) x.regs[6]) := by
  have pos := field_nat s (off := 0x2f0) (by decide)
  refine Frame.afterWrite _ _ _ h.saves (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem commit (h : Commit s x y) (b : BrkBounds x.ram s) (ok : allowed s x) :
    Cert 2 y (Exit s x x.regs[6]) := by
  have write : Inside Workspace (fieldAddr s 0x2f0) 8 := by
    have pos := field_nat s (off := 0x2f0) (by decide)
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  apply Cert.atPc h.pc
  slot_step ip20116f with [h.proc,h.arg]
  · exact write
  slot_step ip201176 with [h.arg]
  apply Cert.done
  refine ⟨rfl,?_,?_,h.mem.words,h.mem.write b ok⟩
  · simpa using h.sp
  · simp

theorem success (h : Commit s x y) (b : BrkBounds x.ram s) (ok : allowed s x)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 10 y (Returned s x x.regs[6]) :=
  (commit h b ok).bind (m := 8) fun _ exit => restore exit ret

theorem unchanged (h : Rounded s x 0x20116f y) : Commit s x y := by
  have e : Unmap.EffectOn s x.ram (stack x) := Unmap.EffectOn.scratch (stack_scratch x)
  refine ⟨h.rip,h.sp,h.proc,h.arg,?_⟩
  rw [h.ram]
  exact ⟨.refl _,e.kept,e.image⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
