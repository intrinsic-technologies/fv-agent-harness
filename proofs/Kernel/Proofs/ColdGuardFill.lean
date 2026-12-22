import Kernel.Proofs.ColdGuardFillSlot
import Kernel.Proofs.ColdGuardSlotRules

namespace Kernel.Proofs.Direct.ColdGuard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem savedWords {s bp ret : Addr} {m m' : Ram} {P : Addr → Prop}
    (frame : Frame P (memStore m s bp) m') (stack : Inside P s 16)
    (fetch : memLoad m (s+8) 64 = ret) :
    memLoad m' s 64 = bp ∧ memLoad m' (s+8) 64 = ret := by
  have limit := stack.1
  have top : Inside P s 8 :=
    ⟨by omega,stack.2.1,fun p lo hi => stack.2.2 p lo (by omega)⟩
  have tail : Inside P (s+8) 8 := stack.sub 8 8 (by decide)
  constructor
  · rw [frame.load top,word64_at]
  · rw [frame.load tail,read_past _ _ _ _ _ ?_,fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega

namespace Fill
open Kernel.Proofs.Direct.Fill
variable {s ret a : Addr} {n : Nat} {x y z : View}

theorem fill (h : Caller s ret a n x) (dest : n ≠ 0 → OffMac a n)
    (start : Loop x s a n 0 y) : GuardCert (4*n) y (Loop x s a n n) := by
  by_cases he : n = 0
  · subst n
    exact .done start
  exact GuardCert.iterate (Loop x s a n)
    (fun hi => ColdGuard.Fill.cycle (h.area he) (dest he) hi) n (Nat.zero_add n) start

theorem restore (h : Caller s ret a n x) (l : Loop x s a n n z) :
    GuardCert 2 z (Post s ret a n x) := by
  obtain ⟨old,get⟩ := savedWords l.frame h.stackArea h.fetch
  have top : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have second : Inside Inputs (s+8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : z.pc = 0x206f0c := l.pc.trans (by simp [next])
  apply GuardCert.atPc pc
  refine GuardCert.issue ip206f0c rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [l.sp]; exact top
  refine GuardCert.retTo ip206f0d ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.sp] using second
  · simpa [View.sp,View.reg,l.sp] using get
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,fun ne => l.exit (by omega),l.empty,l.filled,?_⟩
  · simp [View.put,View.sp,View.reg,l.sp,BitVec.add_assoc]
  · simp [View.put,l.ptr]
  · simp [View.put,l.index]
  · intro j hj free
    simp at free
    obtain ⟨na,nc,sp⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,l.sp,old]
    · simp [View.put,Ne.symm sp,Ne.symm bp]
      exact l.regs j hj (by simp [na,nc,sp,bp])
  · refine Frame.trans ?_ (l.frame.mono fun _ hp => hp.1)
    exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by have := h.stack.1; omega)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem run (h : Caller s ret a n x) (stack : OffMac s 8) (dest : n ≠ 0 → OffMac a n) :
    GuardCert (cost n) x (Post s ret a n x) :=
  (ColdGuard.Fill.entry h stack).bind fun _ start =>
    (ColdGuard.Fill.fill h dest start).bind fun _ done => ColdGuard.Fill.restore h done

end Fill

namespace ZeroPage
open Kernel.Proofs.Direct.ZeroPage
variable {s ret a : Addr} {x y z : View}

theorem clear (h : Entered x a y) (safe : Inside Workspace a 4096) (dest : OffMac a 4096) :
    GuardCert (4*512) y (Loop a y 512) :=
  GuardCert.iterate (Loop a y) (fun hi => ColdGuard.ZeroPage.cycle safe dest hi) 512 rfl h.start

theorem restore (h : Caller s ret a x) (en : Entered x a y) (run : Loop a y 512 z) :
    GuardCert 2 z (Post s ret a x) := by
  have sp : z.regs[4] = s := (run.regs 4 (by decide) (by decide)).trans (en.stack.trans h.saved)
  have eq : y.ram = memStore x.ram s x.regs[5] := by rw [en.ram,h.saved]
  have frame := run.outside
  rw [eq] at frame
  obtain ⟨old,get⟩ := savedWords frame h.stackArea h.fetch
  have top : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have next : Inside Inputs (s+8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : z.pc = 0x206f84 := run.pc
  apply GuardCert.atPc pc
  refine GuardCert.issue ip206f84 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [sp]; exact top
  refine GuardCert.retTo ip206f85 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using next
  · simpa [View.sp,View.reg,sp] using get
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,run.filled,?_⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.add_assoc]
  · simp [View.put,run.arg]
  · simp [View.put,run.index,bump]
  · intro j hj free
    simp at free
    obtain ⟨a,b,c⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,sp,old]
    · simp [View.put,Ne.symm c,Ne.symm bp]
      exact (run.regs j hj (by simp [a,b])).trans (en.regs j hj (by simp [a,b,c,bp]))
  · obtain ⟨f,hf⟩ := en.flags
    rw [run.exit rfl,hf,Form.overwrite]
  · refine Frame.trans ?_ (run.outside.mono fun _ hp => hp.1)
    rw [eq]
    exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by have := h.stack.1; omega)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem run (h : Caller s ret a x) (stack : OffMac s 8) (dest : OffMac a 4096) :
    GuardCert 2060 x (Post s ret a x) := by
  have st : Inside Workspace (x.regs[4]-8) 8 := h.saved.symm ▸ h.low
  have journal : OffMac (x.regs[4]-8) 8 := h.saved.symm ▸ stack
  exact (ColdGuard.ZeroPage.entry h.pc h.arg h.page st journal).bind (m := 2050) fun _ en =>
    (ColdGuard.ZeroPage.clear en h.page dest).bind (m := 2) fun _ loop =>
      ColdGuard.ZeroPage.restore h en loop

end ZeroPage

namespace SlotInit
open Kernel.Proofs.Direct.SlotInit
variable {s : Fin 16} {x y : View} {k : Nat}

theorem step (hk : k < 67) (h : Clear s x k y) :
    GuardCert 2066 y (Clear s x (k+1)) :=
  (ColdGuard.SlotInit.call hk h).bind (m := 2063) fun _ c =>
    (ColdGuard.ZeroPage.run c.inputs ⟨by decide,by decide⟩ (pageOffMac s k hk)).bind
      (m := 3) fun _ ret => ColdGuard.SlotInit.donePage hk h c ret

theorem allPages (h : Clear s x 0 y) : GuardCert (2066*67) y (Clear s x 67) :=
  GuardCert.iterate (Clear s x) (fun lt => ColdGuard.SlotInit.step lt) 67 rfl h

end SlotInit
end Kernel.Proofs.Direct.ColdGuard
