import Kernel.Proofs.EntryRestoreNicWaitStack

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y z t : View} {r : Regs} {m n : Ram} {tick : Addr}

theorem Saved.frame (h : Saved s ret r m) (hs : Slot s)
    (fr : Frame (Window (s-64).toNat 72) m n) : Saved s ret r n := by
  apply h.slice hs
  apply fr.mono
  rcases hs with rfl | rfl <;> simp [Window] <;> intros <;> omega

structure Started (s ret : Addr) (x y : View) : Prop where
  pc : y.pc = 0x209c60
  sp : y.regs[4] = s-72
  bp : y.regs[5] = s-8
  count : y.regs[15] = 0
  saved : Saved s ret x.regs y.ram
  keep : KeepsRegs [0,1,2,4,5,6,15] x.regs y.regs
  frame : Frame (fun p => ¬ Window (s.toNat-96) 96 p) x.ram y.ram

theorem stamp (hs : Slot s) (pc : z.pc = 0x209c4f) (bp : z.regs[5] = s-8) :
    GuardCert 2 z (fun y => y.pc = 0x209c60 ∧ y.regs = z.regs ∧
      y.ram = memStore z.ram (s-64) z.regs[0]) := by
  rcases hs with rfl | rfl
  all_goals
    apply GuardCert.atPc pc
    guard_step ip209c4f with [Form.store64,bp]
    · direct_guard [bp]
    guard_step ip209c53 with []
    exact .done ⟨rfl,rfl,rfl⟩

theorem stamp_frame (hs : Slot s)
    (fr : Frame (fun p => ¬ Window (s-96).toNat 24 p) m n) (v : Addr) :
    Frame (fun p => ¬ Window (s-96).toNat 40 p) m (memStore n (s-64) v) := by
  refine Frame.afterWrite _ _ _ (fr.mono ?_) ?_ ?_
  · intro p no hit
    exact no ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (by omega)⟩
  · rcases hs with rfl | rfl <;> decide
  · rcases hs with rfl | rfl <;> simp [Window] <;> intros <;> omega

theorem clockPost (hs : Slot s) (back : memLoad x.ram s 64 = ret)
    (h : Setup s x y) (c : NanoTime.CallPost (s-96) 0x209c4f y tick z) :
    GuardCert 2 z (Started s ret x) := by
  have bp := (c.regs 5 (by decide) (by decide)).trans h.bp
  apply (stamp hs c.pc bp).weaken
  rintro t ⟨pc,regs,ram⟩
  have fr : Frame (fun p => ¬ Window (s-96).toNat 40 p) (placed s x) t.ram := by
    rw [ram,← h.ram]
    exact stamp_frame hs c.frame _
  refine ⟨pc,?_,?_,?_,?_,?_,?_⟩
  · rw [regs,c.sp]
    rcases hs with rfl | rfl <;> decide
  · rw [regs]; exact bp
  · rw [regs,c.regs 15 (by decide) (by decide),h.count]
  · apply (placed_saved hs back).slice hs
    apply fr.mono
    rcases hs with rfl | rfl <;> simp [Window] <;> intros <;> omega
  · intro j hj keep
    rw [regs,c.regs j hj ?_]
    · exact h.keep j hj (by intro hit; exact keep (by simp at hit; simp; omega))
    · intro hit
      exact keep (by simp at hit; simp; omega)
  · refine ((placed_frame hs x).trans (fr.mono ?_)).mono ?_
    · intro p no hit
      exact no ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (by omega)⟩
    · rcases hs with rfl | rfl <;> simp

theorem prologue (hs : Slot s) (pc : x.pc = 0x209c30) (sp : x.regs[4] = s)
    (back : memLoad x.ram s 64 = ret) (nz : NanoTime.mhz x.ram ≠ 0) :
    GuardCert 32 x (Started s ret x) := by
  apply (save hs pc sp).bind (m := 25)
  intro a ha
  apply (setup hs ha).bind (m := 21)
  intro y h
  have eq : NanoTime.mhz y.ram = NanoTime.mhz x.ram := by
    rw [h.ram]
    apply (placed_frame hs x).load
    rcases hs with rfl | rfl <;> simp [Inside,Window] <;> intros <;> omega
  have sp' : y.regs[4] = s-96+24 := by
    rw [h.sp]
    rcases hs with rfl | rfl <;> decide
  apply (NanoTime.guarded NanoTime.site209c4a h.pc sp'
    (by rcases hs with rfl | rfl <;> decide) (by rcases hs with rfl | rfl <;> decide)
    (by rw [eq]; exact nz)).bind (m := 2)
  rintro z ⟨tick,c⟩
  exact clockPost hs back h c

end Kernel.Proofs.Direct.EntryRestore.Nic.Wait
