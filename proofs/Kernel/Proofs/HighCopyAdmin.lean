import Kernel.Proofs.HighCopyAdminAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc next s dst : Addr} {h n i j : Nat}

structure CopiedReply (w : InitialWorld) (e : PlatformEnv) (dst : Addr)
    (h : Nat) (x y : PlatformState) : Prop where
  ready : NicBar.Ready w e y
  strings : StringStep x y
  pc : y.cpu.RIP = 0x209eef
  keep : KeepsRegs [0,1,2,6,7,8] x.cpu.GPR y.cpu.GPR
  si : y.cpu.GPR[6] = dst
  tag : y.cpu.GPR[8] = bump h
  frame : Frame (fun p => Resume.StableByte w p ∧ ¬ Window dst.toNat 64 p)
    x.cpu.external y.cpu.external
  bytes : ∀ j, j < 64 →
    peek y.cpu.external (dst+bump j) = peek y.cpu.external (bump (slot h)+bump j)

theorem Reply.Progress.finish (cur : Reply.Progress w e dst h b 0x209eeb 16 x)
    (he : EnvValid c6iMetalLayout e) (buf : Reply.Buffer dst) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 1 i x
      (fun _ => CopiedReply w e dst h b) := by
  refine (Reply.store (n := 8) Reply.ip209eeb rfl rfl (by decide) he
    cur.ready cur.answer cur.poll cur.ip buf cur.si cur.dx).weaken ?_
  intro j y post
  refine ⟨post.ready,cur.strings.trans post.strings,post.pc,?_,?_,?_,
    cur.frame.trans post.frame,?_⟩
  · rw [post.regs]
    exact cur.keep
  · rw [post.regs,cur.si]
  · rw [post.regs,cur.tag]
  · intro k lt
    apply post.bytes k lt
    by_cases hit : 8 ≤ k ∧ k < 8+8
    · exact .inl hit
    · exact .inr (cur.bytes k lt (by omega))

theorem copyReply (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (answer : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (pc : x.cpu.RIP = 0x209e7d) (hs : Slot s) (hh : h < 13)
    (bp : x.cpu.GPR[5] = (s-8 : Addr)) (tag : memLoad x.cpu.external (s-56) 64 = bump h)
    (ptr : memLoad x.cpu.external (s-64) 64 = dst) (buf : Inside Workspace dst 64)
    (sep : s.toNat+8 ≤ dst.toNat) (top : dst.toNat+64 ≤ 0x1240000) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 21 i x
      (fun _ => CopiedReply w e dst h x) := by
  have low : 0x123fd60 ≤ s.toNat+8 := by rcases hs with rfl | rfl | rfl <;> decide
  have stack : Reply.Buffer dst := ⟨buf,Nat.le_trans low sep,top⟩
  refine (Reply.firstReads he ready answer poll pc hs hh bp tag).bind (m := 15) ?_
  intro _ _ head
  refine (head.firstStore he hs bp ptr stack).bind (m := 13) ?_
  intro _ _ first
  refine (first.suffix he hh stack).bind (m := 1) ?_
  intro _ _ last
  exact last.finish he stack

end Kernel.Proofs.Direct.NicAdmin.Submit
