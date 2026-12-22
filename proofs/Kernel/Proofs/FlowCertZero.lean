import Kernel.Proofs.FlowCertGuardBridge
import Kernel.Proofs.FlowCertGuardMacros
import Kernel.Proofs.FlowCertGuardOps
import Kernel.Proofs.ZeroPage

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open ZeroPage
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {a : Addr} {x y z : View} {i : Nat}

theorem dmaEntryGuard (pc : x.pc = 0x206f40) (arg : x.regs[7] = a)
    (safe : Inside Dma a 4096) (sp : x.regs[4] = 0x123fe88) :
    NicExec.GuardCert 10 x (Entered x a) := by
  have choose : a >>> 32 = 0 := Form.high_zero _ (by have := safe.1; omega)
  apply NicExec.GuardCert.atPc pc
  guard_flow_206f40 [arg,choose,sp]
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp; rfl
  · simp
  · simp [sp]
  · simp [sp]
  · intro j hj free
    simp at free
    obtain ⟨n0,n1,n4,n5⟩ := free
    simp [Ne.symm n0,Ne.symm n1,Ne.symm n4,Ne.symm n5]
  · exact ⟨_,rfl⟩
  · simp [sp]

theorem dmaCyclePath (safe : Inside Dma a 4096) (hi : i < 512)
    (h : Loop a x i y) : GuardPath 4 y (Loop a x (i+1)) := by
  have pc : y.pc = 0x206f70 := h.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have bounds := safe.1
  have write : Inside Dma (a + BitVec.ofNat 64 (8*i)) 8 := safe.sub _ _ (by omega)
  apply GuardPath.atPc pc
  refine GuardPath.issue (.inr dma206f70) rfl ?_ fun _ => ?_
  · simp [dmaImm,View.ea,View.reg,Disp.value,h.arg,h.index,scaled]
    exact write
  simp only [dmaImm]
  direct_normalize
  path_reg ip206f78 with [h.index,bump_next]
  path_reg ip206f7b with [h.index,bump_next]
  path_branch ip206f82 to 0x206f70 else 0x206f84
  apply GuardPath.done
  simp only [h.arg,scaled]
  obtain ⟨f,fl⟩ := h.flags
  have addr : (offset a i).toNat = a.toNat + 8*i := addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206f70 0x206f84
  · simp [h.arg]
  · simp
  · intro j hj ne
    have hj' : 1 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact h.regs j hj ne
  · rw [fl,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro e
    rw [fl,Form.overwrite,e]
    rfl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (offset a j).toNat = a.toNat + 8*j := addr_sum _ _ (by omega)
      exact (h.filled j lt).past (offset a i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (offset a i) 0#64 h.outside (by omega)
      fun _ out lo up => out (by unfold Window; omega)

theorem dmaRestoreGuard (safe : Inside Dma a 4096) (st : x.regs[4] = 0x123fe88)
    (fetch : memLoad x.ram 0x123fe88 64 = 0x208ddf) (en : Entered x a y)
    (run : Loop a y 512 z) : NicExec.GuardCert 2 z (Post 0x123fe80 0x208ddf a x) := by
  have saved : x.regs[4]-8 = 0x123fe80 := by rw [st]; rfl
  have sp : z.regs[4] = 0x123fe80 :=
    (run.regs 4 (by decide) (by decide)).trans (en.stack.trans saved)
  have stack : Inside (ZeroPage.away a) 0x123fe80 16 := by
    have lo := (safe.2.2 a (Nat.le_refl _) (by omega)).bounds.1
    refine ⟨by decide,by decide,?_⟩
    intro p _ hi
    change p.toNat < 0x123fe90 at hi
    unfold ZeroPage.away Window
    omega
  have eq : y.ram = memStore x.ram 0x123fe80 x.regs[5] := by rw [en.ram,saved]
  have head : Inside (ZeroPage.away a) 0x123fe80 8 := stack.sub 0 8 (by decide)
  have tail : Inside (ZeroPage.away a) 0x123fe88 8 := stack.sub 8 8 (by decide)
  have old : memLoad z.ram 0x123fe80 64 = x.regs[5] := by
    rw [run.outside.load head,eq,word64_at]
  have get : memLoad z.ram 0x123fe88 64 = 0x208ddf := by
    rw [run.outside.load tail,eq,read_past _ _ _ _ _ (by decide),fetch]
  have pc : z.pc = 0x206f84 := run.pc
  apply NicExec.GuardCert.atPc pc
  refine NicExec.GuardCert.issue ip206f84 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  · direct_guard [sp]
  refine guardReturn ip206f85 0x208ddf (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [sp]
  · simp [sp]
    exact get
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,run.filled,?_⟩
  · simp [sp]
  · simp [run.arg]
  · simp [run.index,bump]
  · intro j hj free
    simp at free
    obtain ⟨n0,n1,n4⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [sp]
      exact old
    · simp [Ne.symm n4,Ne.symm bp]
      exact (run.regs j hj (by simp [n0,n1])).trans (en.regs j hj (by simp [n0,n1,n4,bp]))
  · obtain ⟨f,hf⟩ := en.flags
    rw [run.exit rfl,hf,Form.overwrite]
  · refine Frame.trans ?_ (run.outside.mono fun _ hp => hp.1)
    rw [eq]
    exact Frame.afterWrite _ 0x123fe80 x.regs[5] (Frame.refl _) (by decide)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem dmaZeroPagePath (pc : x.pc = 0x206f40) (arg : x.regs[7] = a)
    (safe : Inside Dma a 4096) (st : x.regs[4] = 0x123fe88)
    (fetch : memLoad x.ram 0x123fe88 64 = 0x208ddf) :
    GuardPath 2060 x (Post 0x123fe80 0x208ddf a x) :=
  (GuardPath.ofGuard (dmaEntryGuard pc arg safe st)).bind (m := 2050) fun y en =>
    (GuardPath.iterate (Loop a y) (fun hi => dmaCyclePath safe hi) 512 rfl en.start).bind
      (m := 2) fun _ loop => .ofGuard (dmaRestoreGuard safe st fetch en loop)

end Kernel.Proofs.Direct.FlowCert
