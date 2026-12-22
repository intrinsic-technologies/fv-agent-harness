import Kernel.Proofs.FlowCertTransportEarlyPoll
import Kernel.Proofs.FlowCertTransportEarlyHost
import Kernel.Proofs.NicAdminSubmitHeader

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin NicAdmin.Submit
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.preparePoll
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.testOwner
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.deadlineCheck
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.exhausted
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.retryBranch
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.timeout
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.finish

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc s dst a ret p : Addr} {h n i j k : Nat} {cmd : ByteArray}

theorem adminClock (site : NanoTime.Invocation pc ret) (ok : (pc == 0x202310) = false)
    (other : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (hs : Slot s)
    (ip : x.cpu.RIP = pc) (sp : x.cpu.GPR[4] = s-(72 : Addr)) (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 19 i x
      (fun _ y => Clocked w e s ret x y) := by
  have checked := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.invocation
    (LoaderBoundary.Direction.Checked.NanoTime.invocation site ok) other
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.guarded (x := view x)
    (s := s-96) checked ip (sp.trans hs.clock.2.2) hs.clock.1 hs.clock.2.1 nz
  have plan := guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ step => step.relabel (.inl step.logged.1))).weaken
  rintro j y ⟨path,_,str,post,u,⟨tick,out⟩,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  have frame : Frame (ClockKept w s) x.cpu.external y.cpu.external :=
    (out.frame.mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area x.cpu.external y.cpu.external :=
    frame.mono (fun _ => ClockKept.tables ready.cpu.world hs)
  have eq : y.cpu.GPR = u.regs := mt.regs
  exact ⟨ready_quiet ready post quiet tables,mt.pc.trans out.pc,
    by rw [eq]; exact out.regs,str,frame,tick,by rw [eq]; exact out.ax⟩

theorem startClockKept (out : Signalled w e sig s a ret h cmd i b j x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 19 j x
      (fun _ y => Clocked w e s 0x209e1b x y) := by
  obtain ⟨_,_,_,_,bell,_,_,sent⟩ := out.atBell
  have sp : x.cpu.GPR[4] = s-(72 : Addr) := by
    rw [sent.regs,bell.keep 4 (by decide) (by decide),bell.pre.sp]
  exact adminClock NanoTime.site209e16 rfl (by decide) he sent.ready hs sent.pc sp nz

theorem retryClockKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (hs : Slot s) (ip : x.cpu.RIP = 0x209e5c) (sp : x.cpu.GPR[4] = s-(72 : Addr))
    (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 19 i x
      (fun _ y => Clocked w e s 0x209e61 x y) :=
  adminClock NanoTime.site209e5c rfl (by decide) he ready hs ip sp nz

theorem startPollKept (out : Signalled w e sig s a ret h cmd i b j x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (si : b.cpu.GPR[6] = dst)
    (buf : ReplyBuffer s dst) (count : b.cpu.GPR[1] = 0x17d78400)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) (p : DmaRun.Polling h x) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 33 j x
      (fun _ y => PollAt w e s a dst ret h b y ∧ y.cpu.RIP = 0x209e50) := by
  refine (pcHistory (startClockKept out he hs nz)).bind (m := 14) ?_
  rintro k z ⟨prior,_,tm⟩
  have pre := (out.saved hs dst).clock hs buf tm
  have poll := p.through (pollSpan (w := w) p.dma (prior.map fun _ _ _ _ _ q => q.1))
  obtain ⟨ptr,tag,left⟩ := out.arguments tm
  have ne : z.cpu.GPR[14].setWidth 32 ≠ 0 := by rw [left,count]; decide
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.preparePoll (x := view z)
    hs p.small tm.pc pre.bp (ptr.trans si) tag ne
  have plan := guarded (i := k) (sig := sig) he pre.ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inl u.logged.1))).weaken
  rintro l y ⟨path,_,str,live,u,done,mt,fr⟩
  exact ⟨pre.prepared hs buf poll (by rw [tm.frequency hs]; exact nz) path str live done mt fr,
    mt.pc.trans done.pc⟩

theorem loadOwnerKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e50) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 1 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧ y.cpu.RIP = 0x209e55 ∧
      y.cpu.GPR[14] = x.cpu.GPR[14] ∧
      ((view y).regs[0] ≠ 0 → DmaRun.Answer h y.nic.dev y.cpu.external)) := by
  have addr : (view x).ea (.sib 12 none 0 .none) 5 = bump (NicAdmin.slot h) + 3 := by
    change (view x).regs[12] + (0 : Addr) = _
    exact (BitVec.add_zero ((view x).regs[12])).trans pre.addr
  have guard : Inside FlowCert.Dma ((view x).ea (.sib 12 none 0 .none) 5) 1 := by
    rw [addr]
    exact (DmaRun.acq_inside h 3 1 (by decide)).mono DmaRun.acq_dma
  have plan := loadPlan (i := i) (sig := sig) ip209e50 he pre.ready.toReady
    pre.ready.dmaBacked pc guard (by unfold OutsideEntry; decide)
  apply (plan.map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inr u.logged.1))).weaken
  intro j y out
  obtain ⟨poll,hit⟩ := sampleOwner pre.polling out addr
  obtain ⟨k,d,o,_,_,mt,_,wit⟩ := out.last
  have regs : (view y).regs = Vector.set (view d).regs 0
      ((memLoad d.cpu.external ((view d).ea (.sib 12 none 0 .none) 5) 8).setWidth 64) :=
    wit.result.regs
  rw [mt.regs] at regs
  have keep : KeepsRegs [0] x.cpu.GPR y.cpu.GPR := by
    change KeepsRegs [0] (view x).regs (view y).regs
    rw [regs]
    intro r hr ne
    simp at ne
    simp [Ne.symm ne]
  exact ⟨pre.advance (ready_load pre.ready out) (StringStep.load out (fun _ _ => rfl)) poll
      (keep.mono (by simp)) (out.frame.mono fun _ hp => hp.1),
    wit.result.pc.trans (congrArg (fun ip : Addr => ip + 5) wit.ip),
    keep 14 (by decide) (by decide),hit⟩

theorem sampleKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e50) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 4 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧
      ((y.cpu.RIP = 0x209e7d ∧ DmaRun.Answer h y.nic.dev y.cpu.external) ∨
       (y.cpu.RIP = 0x209e5c ∧ y.cpu.GPR[14] = x.cpu.GPR[14]))) := by
  refine (loadOwnerKept pre he pc).bind (m := 3) ?_
  rintro k z ⟨cur,ip,left,hit⟩
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.testOwner (x := view z) ip cur.owner
  have plan := guarded (i := k) (sig := sig) he cur.ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inl u.logged.1))).weaken
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  have regs : y.cpu.GPR = u.regs := mt.regs
  rw [done.ram] at fr
  refine ⟨cur.ordinary path str live (by rw [regs]; exact done.keep.mono (by simp)) fr,?_⟩
  rcases done.path with ⟨ok,ne⟩ | retry
  · have poll := path.map (Q := PollEdge w e sig) fun _ _ _ _ _ q => .inl q.1
    exact .inl ⟨mt.pc.trans ok,
      ((hit ne).through cur.polling.dma (pollSpan cur.polling.dma poll) cur.polling.ready).1⟩
  · exact .inr ⟨mt.pc.trans retry,by rw [regs]; exact (done.keep 14 (by decide) (by decide)).trans left⟩

theorem checkTimeKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e5c) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 24 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧
      (y.cpu.RIP = 0x209f16 ∨ (y.cpu.RIP = 0x209e74 ∧
        (y.cpu.GPR[1].setWidth 8 = 0 → Probe.count y.cpu.GPR[14] < Probe.count x.cpu.GPR[14])))) := by
  refine (pcHistory (retryClockKept he pre.ready pre.hs pc pre.sp pre.nz)).bind (m := 5) ?_
  rintro k z ⟨prior,_,tm⟩
  have poll := pre.polling.through (pollSpan (w := w) pre.polling.dma
    (prior.map fun _ _ _ _ _ q => q.1))
  have cur := pre.advance tm.ready tm.strings poll (tm.keep.mono (by simp)) tm.frame
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.deadlineCheck (x := view z) tm.pc
  have plan := guarded (i := k) (sig := sig) he cur.ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inl u.logged.1))).weaken
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  have regs : y.cpu.GPR = u.regs := mt.regs
  rw [done.ram] at fr
  refine ⟨cur.ordinary path str live (by rw [regs]; exact done.keep.mono (by simp)) fr,?_⟩
  have ip : y.cpu.RIP = deadline (view z) := mt.pc.trans done.pc
  unfold deadline at ip
  split at ip
  · exact .inl ip
  · refine .inr ⟨ip,?_⟩
    rw [regs,← tm.keep 14 (by decide) (by decide)]
    exact done.decreases

theorem exhaustKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e78) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 1 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧ y.cpu.RIP = 0x209f16) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.exhausted (x := view x) pc
  have plan := guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inl u.logged.1))).weaken
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  have regs : y.cpu.GPR = x.cpu.GPR := mt.regs.trans done.regs
  rw [done.ram] at fr
  exact ⟨pre.ordinary path str live (by rw [regs]; exact .refl _ _) fr,mt.pc.trans done.pc⟩

theorem branchKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e74) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 2 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧ y.cpu.GPR = x.cpu.GPR ∧
      y.cpu.RIP = (if x.cpu.GPR[1].setWidth 8 = 0 then 0x209e50 else 0x209e78)) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.retryBranch (x := view x) pc
  have plan := guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inl u.logged.1))).weaken
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  have regs : y.cpu.GPR = x.cpu.GPR := mt.regs.trans done.regs
  rw [done.ram] at fr
  exact ⟨pre.ordinary path str live (by rw [regs]; exact .refl _ _) fr,regs,mt.pc.trans done.pc⟩

theorem retryKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e5c) :
    Resume.Plan e sig (Kept (PollEdge w e sig)) i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧
      (y.cpu.RIP = 0x209f16 ∨ (y.cpu.RIP = 0x209e50 ∧
        Probe.count y.cpu.GPR[14] < Probe.count x.cpu.GPR[14]))) := by
  refine (checkTimeKept (i := i) (sig := sig) pre he pc).plan.bind ?_
  rintro j z ⟨cur,route⟩
  rcases route with timeout | ⟨next,dec⟩
  · exact .here ⟨cur,.inl timeout⟩
  refine (branchKept (i := j) (sig := sig) cur he next).plan.bind ?_
  rintro k y ⟨post,regs,ip⟩
  split at ip
  · rename_i again
    exact .here ⟨post,.inr ⟨ip,by rw [regs]; exact dec again⟩⟩
  · exact (exhaustKept (i := k) (sig := sig) post he ip).plan.weaken fun out => ⟨out.1,.inl out.2⟩

theorem timeoutPlanKept (pre : PollSaved w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (low : ret.toNat < 2^30)
    (ip : x.cpu.RIP = 0x209f16) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 9 i x
      (fun _ y => CallReturned w e s a dst ret h b y ∧ y.cpu.GPR[0] = 0) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.timeout (x := view x)
    hs low ip pre.sp pre.saved pre.keep
  have plan := guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ step => step.relabel (.inl step.logged.1))).weaken
  rintro j y ⟨path,_,str,live,u,⟨done,zero⟩,mt,fr⟩
  have regs : y.cpu.GPR = u.regs := mt.regs
  refine ⟨pre.close path str live done mt fr ?_,by rw [regs,zero]⟩
  exact fun nz => (nz (by rw [zero]; rfl)).elim

theorem finishPlanKept (pre : PollSaved w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (low : ret.toNat < 2^30)
    (ip : x.cpu.RIP = 0x209eef) (si : x.cpu.GPR[6] = dst) (buf : ReplyBuffer s dst)
    (tag : x.cpu.GPR[8] = bump h) (hh : h < 13) (answer : DmaRun.Answer h x.nic.dev x.cpu.external)
    (ready : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (copy : ∀ n < 64, peek x.cpu.external (dst + bump n) =
      peek x.cpu.external (bump (NicAdmin.slot h) + bump n)) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) (NicAdmin.Check.cost x.cpu.external dst h + 8) i x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  have area := buf.inside hs
  have ident : x.cpu.GPR[8].setWidth 32 = BitVec.ofNat 32 h := by
    rw [tag,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  have bx : x.cpu.GPR[3].setWidth 32 = 1 := by rw [pre.owner]; rfl
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.finish (x := view x)
    hs low ip pre.sp pre.saved pre.keep si (area.mono fun _ hp => .inl hp) bx ident hh
  have plan := guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ step => step.relabel (.inl step.logged.1))).weaken
  rintro j y ⟨path,_,str,live,u,⟨done,ok⟩,mt,fr⟩
  refine pre.close path str live done mt fr ?_
  intro yes
  have poll := path.map (Q := PollEdge w e sig) fun _ _ _ _ _ q => .inl q.1
  obtain ⟨post,acq⟩ := answer.through pre.ready.dma (pollSpan pre.ready.dma poll) ready
  have stack : Frame Workspace x.cpu.external y.cpu.external := by
    rw [done.ram] at fr
    exact fr.mono fun _ hp => Inputs.stable live.cpu.world (.inl hp)
  have good : Accepted x.cpu.external dst h := by
    have checked := ok yes
    rw [done.ram] at checked
    exact checked
  refine ⟨good.copied (fun n hn => (stack _ (area.byte n (by omega))).symm),?_,post⟩
  have whole : Inside DmaRun.AcqArea (bump (NicAdmin.slot h)) 64 := by
    simpa [bump] using DmaRun.acq_inside h 0 64 (by decide)
  intro n hn
  exact (stack _ (area.byte n hn)).trans ((copy n hn).trans (acq _ (whole.byte n hn)).symm)

end Kernel.Proofs.Direct.NetRun.Early
