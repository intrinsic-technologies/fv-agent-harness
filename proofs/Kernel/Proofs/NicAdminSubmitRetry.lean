import Kernel.Proofs.NicAdminSubmitSample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {s a dst ret p : Addr} {i j k h : Nat} {cmd : ByteArray}

theorem PollAt.checkTime (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e5c) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 24 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧
      (y.cpu.RIP = 0x209f16 ∨ (y.cpu.RIP = 0x209e74 ∧
        (y.cpu.GPR[1].setWidth 8 = 0 → Probe.count y.cpu.GPR[14] < Probe.count x.cpu.GPR[14])))) := by
  refine (retryClock he pre.ready pre.hs pc pre.sp pre.nz).history.bind (m := 5) ?_
  rintro k z ⟨prior,_,tm⟩
  have poll := pre.polling.through (pollSpan (w := w) pre.polling.dma
    (prior.map fun _ _ _ _ _ q => q.1))
  have cur := pre.advance tm.ready tm.strings poll (tm.keep.mono (by simp)) tm.frame
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.deadlineCheck (x := view z) tm.pc
  have plan := StringStep.guarded (i := k) (sig := sig) he cur.ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).weaken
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

theorem PollAt.exhaust (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e78) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 1 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧ y.cpu.RIP = 0x209f16) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.exhausted (x := view x) pc
  have plan := StringStep.guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).weaken
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  have regs : y.cpu.GPR = x.cpu.GPR := mt.regs.trans done.regs
  rw [done.ram] at fr
  exact ⟨pre.ordinary path str live (by rw [regs]; exact .refl _ _) fr,mt.pc.trans done.pc⟩

theorem PollAt.branch (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e74) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 2 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧ y.cpu.GPR = x.cpu.GPR ∧
      y.cpu.RIP = (if x.cpu.GPR[1].setWidth 8 = 0 then 0x209e50 else 0x209e78)) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.retryBranch (x := view x) pc
  have plan := StringStep.guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).weaken
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  have regs : y.cpu.GPR = x.cpu.GPR := mt.regs.trans done.regs
  rw [done.ram] at fr
  exact ⟨pre.ordinary path str live (by rw [regs]; exact .refl _ _) fr,regs,mt.pc.trans done.pc⟩

theorem PollAt.retry (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e5c) :
    Resume.Plan e sig (PC.protect (PollEdge w e sig)) i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧
      (y.cpu.RIP = 0x209f16 ∨ (y.cpu.RIP = 0x209e50 ∧
        Probe.count y.cpu.GPR[14] < Probe.count x.cpu.GPR[14]))) := by
  refine (pre.checkTime (i := i) (sig := sig) he pc).plan.bind ?_
  rintro j z ⟨cur,route⟩
  rcases route with timeout | ⟨next,dec⟩
  · exact .here ⟨cur,.inl timeout⟩
  refine (cur.branch (i := j) (sig := sig) he next).plan.bind ?_
  rintro k y ⟨post,regs,ip⟩
  split at ip
  · rename_i again
    exact .here ⟨post,.inr ⟨ip,by rw [regs]; exact dec again⟩⟩
  · exact (post.exhaust (i := k) (sig := sig) he ip).plan.weaken fun out => ⟨out.1,.inl out.2⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
