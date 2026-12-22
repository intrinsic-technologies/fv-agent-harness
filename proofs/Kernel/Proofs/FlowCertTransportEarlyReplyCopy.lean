import Kernel.Proofs.FlowCertTransportEarlyReply
import Kernel.Proofs.HighCopyAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin NicAdmin.Submit
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicAdmin.Submit.Reply
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc s dst a ret p : Addr} {h n i j k : Nat} {cmd : ByteArray}
  {r : BitVec 5} {disp : BitVec 32} {code : List UInt8} {d : Disp}
  {src : BitVec 3} {offset : BitVec 8}

theorem replyHead (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (ans : DmaRun.Answer h b.nic.dev b.cpu.external)
    (poll : DmaRun.PollReady b.nic.cfg b.nic.dev b.cpu.external)
    (ip : b.cpu.RIP = 0x209e7d) (hs : Slot s) (hh : h < 13)
    (bp : b.cpu.GPR[5] = (s-8 : Addr)) (tag : memLoad b.cpu.external (s-56) 64 = bump h) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 6 i b
      (fun _ => Head w e h b) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.Reply.setup
    (x := view b) ip hs hh bp tag
  refine (replyOrdinary he ready ans poll cert ?_).bind (m := 2) ?_
  · rintro a ⟨_,_,_,_,_,ram⟩
    rw [ram]
    exact .refl _
  rintro j x ⟨pre,a,⟨rip,ax,di,idx,keep,ram⟩,mt,fr⟩
  have regs : x.cpu.GPR = a.regs := mt.regs
  have offset : x.cpu.GPR[0] = bump (h*64) := by rw [regs,ax]
  have base : x.cpu.GPR[7] = 0x1601000 := by rw [regs,di]
  refine (replyRead (n := 0) (r := 1) ip209e8c (by unfold OutsideEntry; decide) rfl (by decide)
    he pre.ready pre.answer pre.poll (mt.pc.trans rip) hh offset base).bind (m := 1) ?_
  intro k y first
  have index : y.cpu.GPR[0] = bump (h*64) :=
    (first.keep 0 (by decide) (by decide)).trans offset
  have src : y.cpu.GPR[7] = 0x1601000 :=
    (first.keep 7 (by decide) (by decide)).trans base
  refine (replyRead (n := 8) (r := 2) ip209e94 (by unfold OutsideEntry; decide) rfl (by decide)
    he first.ready first.answer first.poll first.pc hh index src).weaken ?_
  intro l z second
  have acq := first.toStep.trans second.toStep
  rw [ram] at fr
  refine ⟨pre.trans acq,second.pc,?_,(second.keep 0 (by decide) (by decide)).trans index,
    ?_,?_,(second.keep 7 (by decide) (by decide)).trans src,?_,
    fr.trans (first.frame.trans second.frame)⟩
  · have old : KeepsRegs [0,7,8] b.cpu.GPR x.cpu.GPR := by rw [regs]; exact keep
    exact (old.mono (by simp)).trans ((first.keep.mono (by simp)).trans
      (second.keep.mono (by simp)))
  · rw [second.keep 1 (by decide) (by decide),acq.word_eq (n := 0) (by decide)]
    exact first.value
  · rw [second.toStep.word_eq (n := 8) (by decide)]
    exact second.value
  · rw [second.keep 8 (by decide) (by decide),first.keep 8 (by decide) (by decide),regs,idx]

theorem replyFirstStore (head : Head w e h b x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (bp : b.cpu.GPR[5] = (s-8 : Addr))
    (ptr : memLoad b.cpu.external (s-64) 64 = dst) (buf : Reply.Buffer dst) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 2 i x
      (fun _ => Reply.Progress w e dst h b 0x209ea3 64) := by
  have base := (head.keep 5 (by decide) (by decide)).trans bp
  have loc : Inside (Resume.StableByte w) (s-64) 8 :=
    (Reply.stack hs).2.mono fun _ hp => Inputs.stable head.ready.cpu.world hp
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.Reply.pointer
    (x := view x) head.pc hs base ((head.frame.load (n := 64) loc).trans ptr)
  refine (replyOrdinary he head.ready head.answer head.poll cert ?_).bind (m := 1) ?_
  · rintro a ⟨_,_,_,ram⟩
    rw [ram]
    exact .refl _
  rintro j y ⟨pre,a,⟨rip,si,keep,ram⟩,mt,fr⟩
  have regs : y.cpu.GPR = a.regs := mt.regs
  have ptr' : y.cpu.GPR[6] = dst := by rw [regs,si]
  have same : KeepsRegs [6] x.cpu.GPR y.cpu.GPR := by rw [regs]; exact keep
  have cx : y.cpu.GPR[1] = word h 0 y := by
    rw [same 1 (by decide) (by decide),head.cx,pre.word_eq (n := 0) (by decide)]
  refine (replyStore (n := 0) ip209ea0 rfl rfl rfl (by decide) he pre.ready pre.answer pre.poll
    (mt.pc.trans rip) buf ptr' cx).weaken ?_
  intro k z post
  have path := pre.trans post.toStep
  rw [ram] at fr
  refine ⟨head.toStep.trans path,post.pc,?_,?_,?_,?_,?_,?_,
    ((head.frame.trans fr).mono fun _ hp => hp.1).trans post.frame,?_⟩
  · rw [post.regs]
    exact (head.keep.mono (by simp)).trans (same.mono (by simp))
  · intro _
    rw [post.regs,same 0 (by decide) (by decide),head.ax]
  · rw [post.regs,same 2 (by decide) (by decide),head.dx,path.word_eq (n := 8) (by decide)]
  · rw [post.regs,ptr']
  · rw [post.regs,same 7 (by decide) (by decide),head.di]
  · rw [post.regs,same 8 (by decide) (by decide),head.tag]
  · intro j lt done
    exact post.bytes j lt (.inl ⟨Nat.zero_le _,by omega⟩)

theorem replyAdvance (cur : Reply.Progress w e dst h b pc (n+8) x)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Reply.Buffer dst)
    (rd : LoadSite pc (load64 0x48 src (address disp)))
    (wr : Direct.Site (pc+8) (Form.store64 0x48 src (.base 6 (.d8 offset))))
    (noRead : OutsideEntry pc)
    (noWrite : (pc+8 == 0x202310) = false) (other : (pc+8 == 0x205b90) = false)
    (fromSlot : disp.signExtend 64 = 0x1000 + bump n)
    (toStack : offset.signExtend 64 = bump n)
    (lo : 16 ≤ n) (hi : n+8 ≤ 64)
    (small : (Form.operandReg 0x48 src).toNat ≤ 1)
    (useAx : 24 ≤ n → (Form.operandReg 0x48 src).toNat ≠ 0) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 2 i x
      (fun _ => Reply.Progress w e dst h b (pc+8+4) n) := by
  refine (replyRead (n := n) (r := Form.operandReg 0x48 src) rd noRead fromSlot hi
    he cur.ready cur.answer cur.poll cur.ip hh (cur.ax (by omega)) cur.di).bind (m := 1) ?_
  intro j y got
  have si := (got.keep 6 (by decide) (by simp; omega)).trans cur.si
  have val := got.value.trans (got.toStep.word_eq hi).symm
  refine (replyStore (n := n) wr noWrite other toStack hi he got.ready got.answer got.poll got.pc buf si val).weaken ?_
  intro k z wrote
  exact cur.extend buf got wrote small useAx

theorem replySuffix (cur : Reply.Progress w e dst h b 0x209ea3 64 x)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Reply.Buffer dst) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 12 i x
      (fun _ => Reply.Progress w e dst h b 0x209eeb 16) := by
  refine (replyAdvance (n := 56) cur he hh buf ip209ea3 ip209eab
    (by unfold OutsideEntry; decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 10) ?_
  intro _ _ a
  refine (replyAdvance (n := 48) a he hh buf ip209eaf ip209eb7
    (by unfold OutsideEntry; decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 8) ?_
  intro _ _ c
  refine (replyAdvance (n := 40) c he hh buf ip209ebb ip209ec3
    (by unfold OutsideEntry; decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 6) ?_
  intro _ _ d
  refine (replyAdvance (n := 32) d he hh buf ip209ec7 ip209ecf
    (by unfold OutsideEntry; decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 4) ?_
  intro _ _ f
  refine (replyAdvance (n := 24) f he hh buf ip209ed3 ip209edb
    (by unfold OutsideEntry; decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 2) ?_
  intro _ _ g
  exact replyAdvance (n := 16) g he hh buf ip209edf ip209ee7
    (by unfold OutsideEntry; decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)

theorem replyLast (cur : Reply.Progress w e dst h b 0x209eeb 16 x)
    (he : EnvValid c6iMetalLayout e) (buf : Reply.Buffer dst) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 1 i x
      (fun _ => CopiedReply w e dst h b) := by
  refine (replyStore (n := 8) Reply.ip209eeb rfl rfl rfl (by decide) he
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

theorem copyReplyKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (answer : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (pc : x.cpu.RIP = 0x209e7d) (hs : Slot s) (hh : h < 13)
    (bp : x.cpu.GPR[5] = (s-8 : Addr)) (tag : memLoad x.cpu.external (s-56) 64 = bump h)
    (ptr : memLoad x.cpu.external (s-64) 64 = dst) (buf : Inside Workspace dst 64)
    (sep : s.toNat+8 ≤ dst.toNat) (top : dst.toNat+64 ≤ 0x1240000) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 21 i x
      (fun _ => CopiedReply w e dst h x) := by
  have low : 0x123fd60 ≤ s.toNat+8 := by rcases hs with rfl | rfl | rfl <;> decide
  have stack : Reply.Buffer dst := ⟨buf,Nat.le_trans low sep,top⟩
  refine (replyHead he ready answer poll pc hs hh bp tag).bind (m := 15) ?_
  intro _ _ head
  refine (replyFirstStore head he hs bp ptr stack).bind (m := 13) ?_
  intro _ _ first
  refine (replySuffix first he hh stack).bind (m := 1) ?_
  intro _ _ last
  exact replyLast last he stack

end Kernel.Proofs.Direct.NetRun.Early
