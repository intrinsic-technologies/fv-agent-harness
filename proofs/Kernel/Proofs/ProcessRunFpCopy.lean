import Kernel.Proofs.ProcessRunCopyCalls
import Kernel.Proofs.HighCopySlotLoop

namespace Kernel.Proofs.Direct.SlotModel
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule PrepCopy.Bus.ip206e70
slot_rule PrepCopy.Bus.ip206e74

namespace ProcessRun
variable {p c : Fin 16} {x y : View} {k : Nat} {rs : Regs} {m : Ram}

theorem entry_nat (i : Fin 16) : (entryAddr i).toNat = 0x20d210 + 912*i.val :=
  addr_nat (n := 0x20d210 + 912*i.val) (by omega)

theorem fp_area (i : Fin 16) : Inside Workspace (entryAddr i) 512 := by
  unfold Inside
  rw [entry_nat]
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem fp_separate (diff : p ≠ c) :
    Separate (entryAddr c) 512 (entryAddr p) 512 := by
  have ne : p.val ≠ c.val := fun eq => diff (Fin.ext eq)
  unfold Separate
  rw [entry_nat,entry_nat]
  omega

abbrev FpLoop (p c : Fin 16) (x : View) :=
  Direct.HighCopy.Loop x 0x123fee0 (entryAddr c) (entryAddr c) (entryAddr p) 512

abbrev FpCopied (p c : Fin 16) (x : View) :=
  Direct.HighCopy.Post 0x123fee0 0x2014b0 (entryAddr c) (entryAddr c) (entryAddr p) 512 x

theorem fp_byte (diff : p ≠ c) (src : x.regs[6] = entryAddr p)
    (hk : k < 512) (loop : FpLoop p c x k y) :
    Cert 5 y (FpLoop p c x (k+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [Direct.PrepCopy.next,Nat.ne_of_lt hk])
  have si := (loop.regs 6 (by decide) (by decide)).trans src
  have idx : y.regs[1] = bump k := loop.idx.trans (ite_eq_right (by omega))
  apply Cert.atPc pc
  slot_step PrepCopy.Bus.ip206e70 with [si,idx]
  · exact ((fp_area p).sub k 1 hk).mono fun _ => Workspace.input
  slot_step PrepCopy.Bus.ip206e74 with [loop.ptr,idx]
  · exact (fp_area c).sub k 1 hk
  exact HighCopy.copy_tail (fp_separate diff) (by decide) hk loop

theorem fork_memcpy (diff : p ≠ c)
    (call : ForkCall rs p c m 0x206e60 0x2014b0 (entryAddr c) x)
    (src : x.regs[6] = entryAddr p) (len : x.regs[2] = 512) :
    Cert 2569 x (FpCopied p c x) := by
  have area : Inside Workspace 0x123fee0 16 := by slot_guard []
  have low : Inside Workspace 0x123fee0 8 := by slot_guard []
  have spill : 512 ≠ 0 → Separate 0x123fee0 8 (entryAddr p) 512 := by
    intro _
    unfold Separate
    rw [entry_nat]
    simp only [BitVec.reduceToNat]
    omega
  have out : 512 ≠ 0 → Separate 0x123fee0 16 (entryAddr c) 512 := by
    intro _
    unfold Separate
    rw [entry_nat]
    simp only [BitVec.reduceToNat]
    omega
  have start : Cert 7 x (FpLoop p c x 0) :=
    PrepCopy.Bus.entry (s := 0x123fee0) (n := 512) call.pc call.sp call.dst len low spill (by decide)
  apply Cert.bind (m := 2562) start
  intro y h
  apply Cert.bind (m := 2) (Cert.iterate (FpLoop p c x) (fun lt => fp_byte diff src lt) 512 rfl h)
  intro z complete
  exact HighCopy.copy_restore area (by decide) out call.fetch len complete

structure FpReady (rs : Regs) (p c : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x2014b0
  sp : y.regs[4] = 0x123fef0
  regs : ForkLocals rs p c y.regs
  copied : Direct.PrepCopy.Copied x.ram y.ram (entryAddr c) (entryAddr p) 512
  frame : Frame (fun q => ¬ Window (entryAddr c).toNat 512 q ∧ ¬ Window 0x123fee0 16 q)
    x.ram y.ram

theorem fork_fp_copy (diff : p ≠ c) (pc : x.pc = 0x201497) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (ok : x.regs[0] = 0) :
    Cert 2575 x (FpReady rs p c x) := by
  apply Cert.bind (m := 2569) (fork_context_call pc sp a ok)
  rintro y ⟨h,src,len⟩
  apply Cert.weaken (fork_memcpy diff h src len)
  intro z out
  refine ⟨out.pc,out.sp,h.regs.keep (out.regs.mono ?_),?_,?_⟩
  · simp
  · intro k hk
    rw [out.copied k hk,h.ram]
    have addr : (entryAddr p + bump k).toNat = (entryAddr p).toNat + k :=
      addr_sum _ _ (by rw [entry_nat]; omega)
    have fr : Frame (fun q => ¬ Window 0x123fee8 8 q) x.ram
        (memStore x.ram 0x123fee8 0x2014b0#64) :=
      Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hx lo hi => hx ⟨lo,hi⟩
    have apart : ¬ Window 0x123fee8 8 (entryAddr p + bump k) := by
      unfold Window
      rw [addr,entry_nat]
      omega
    exact congrArg (fun v : Option UInt8 => some (v.getD 0)) (fr _ apart)
  · refine Frame.trans (m' := y.ram) ?_ (out.frame.mono ?_)
    · rw [h.ram]
      refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
      intro q hq lo hi
      change 0x123fee8 ≤ q.toNat at lo
      change q.toNat < 0x123fee8 + 8 at hi
      exact hq.2 (by unfold Window; omega)
    · intro q hq
      refine ⟨hq.1,?_⟩
      change ¬ Window 0x123fee0 8 q
      intro hit
      exact hq.2 ⟨hit.1,by have := hit.2; omega⟩

theorem FpReady.roles (h : FpReady rs p c x y) : Frame RoleBytes x.ram y.ram := by
  apply h.frame.mono
  rintro q ⟨i,w⟩
  unfold Window at *
  rw [entry_nat]
  by_cases eq : i.val = c.val <;> constructor <;> omega

theorem FpReady.saved (h : FpReady rs p c x y) (s : ForkSaved rs x.ram) :
    ForkSaved rs y.ram := by
  apply s.frame
  apply h.frame.mono
  intro q w
  unfold Window at *
  rw [entry_nat]
  constructor <;> omega

end ProcessRun
end Kernel.Proofs.Direct.SlotModel
