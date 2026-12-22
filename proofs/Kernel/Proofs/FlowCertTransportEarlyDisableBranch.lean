import Kernel.Proofs.FlowCertTransportEarlyDisableRun
import Kernel.Proofs.NicBarDisableBranch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkDisable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.LinkDisable.test
early_guard_full Kernel.Proofs.Direct.NicBar.LinkDisable.accepted
early_guard_full Kernel.Proofs.Direct.NicBar.LinkDisable.rejected

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem disableResumeKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = 0x209322)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 4 i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.RIP = 0x209331 ∧ y.cpu.GPR = copied x.cpu.GPR) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.LinkDisable.test (v := view x) ip
  refine (linkRegistersKept (i := i) (sig := sig) he ready cert).bind (m := 2) ?_
  rintro k z ⟨early,pc,regs⟩
  have next := Local.Kernel.Proofs.Direct.NicBar.LinkDisable.accepted (v := view z) (pc.trans (ite_eq_right ok))
  apply (linkRegistersKept (i := k) (sig := sig) he early.ready next).weaken
  rintro j y ⟨last,rip,result⟩
  refine ⟨early.trans last,rip,?_⟩
  change y.cpu.GPR = copied z.cpu.GPR at result
  change z.cpu.GPR = x.cpu.GPR at regs
  rw [result,regs]

theorem disableFailKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = 0x209322)
    (bad : x.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 4 i x
      (fun j y => LinkPoll.Part w e sig i x j y ∧ y.cpu.RIP = 0x208ed0 ∧
        y.cpu.GPR = x.cpu.GPR ∧ memLoad y.cpu.external 0x62a9dc 32 = 3) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.LinkDisable.test (v := view x) ip
  refine (linkRegistersKept (i := i) (sig := sig) he ready cert).bind (m := 2) ?_
  rintro k z ⟨early,pc,regs⟩
  have next := Local.Kernel.Proofs.Direct.NicBar.LinkDisable.rejected (v := view z) (pc.trans (ite_eq_left bad))
  have fr : Frame (LinkPoll.protectedByte w) z.cpu.external (memStore z.cpu.external 0x62a9dc 3#32) :=
    Frame.afterWrite _ 0x62a9dc 3#32 (.refl _) (by decide) fun _ hp lo hi => hp.2.1 ⟨lo,hi⟩
  apply (runPartKept (i := k) (sig := sig) he early.ready next fr).weaken
  rintro j y ⟨last,rip,result,kept⟩
  have first : LinkPoll.Part w e sig i x k z :=
    ⟨early.ready,early.frame.mono fun _ hp => hp.1,early.string,early.path⟩
  have hit : Inside Inputs 0x62a9dc 4 := by direct_guard []
  exact ⟨first.trans last,rip,result.trans regs,
    (kept.load (n := 32) (hit.mono fun _ => Inputs.stable ready.cpu.world)).trans
      (read_back _ 0x62a9dc 3#32 (by decide) (by decide))⟩

variable {start : Nat} {up : Bool}

theorem disableBranchKept (ret : LinkDisable.Returned w e sig b start h up k x l z)
    (cmd : LinkDisable.Entered w e sig b start h up i a k x) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 4 l z
      (LinkDisable.Next w e sig b start h up l z) := by
  have stack : z.cpu.GPR[4] = 0x123fe90 := ret.out.sp
  by_cases bad : z.cpu.GPR[0].setWidth 32 = 0
  · have plan := disableFailKept (i := l) (sig := sig) hb.2.1 ret.out.ready ret.out.pc bad
    apply ((pcHistory plan).map (Q := Kept (Assembly.Tick w e sig b))
      (fun _ _ _ _ _ p => p.relabel (.nicRead p.logged.1))).weaken
    rintro j y ⟨path,_,part,pc,regs,code⟩
    obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb ret.history.tx ret.history.mac ret.zero path
      (part.path.map fun _ _ _ _ _ q => q.noTx)
    exact ⟨part,path,hist,zero,part.rx ret.rx,by rw [regs,stack],.inl ⟨pc,code⟩⟩
  obtain ⟨paid,queues,d,off⟩ := ret.accepted bad
  have plan := disableResumeKept (i := l) (sig := sig) hb.2.1 ret.out.ready ret.out.pc bad
  apply ((pcHistory plan).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ p => p.relabel (.nicRead p.logged.1))).weaken
  rintro j y ⟨path,_,part,pc,regs⟩
  have ctl := (paid.state.throughQuiet part.path).1
  have clear := ret.armed.later.frame (LinkDisable.acq ctl.mem)
  obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb ret.history.tx ret.history.mac ret.zero path
    (part.path.map fun _ _ _ _ _ q => q.noTx)
  have keep := ret.out.keep
  have bx := (congrArg BitVec.toNat (keep 3 (by decide) (by decide))).trans cmd.bx
  have disabled := off.through ctl.edges paid.actual paid.covered
  have rx := part.rx ret.rx
  have entry : LinkDrain.Begin w e sig b start d h up j y := by
    refine ⟨part.ready,pc,?_,?_,?_,?_,?_,?_,cmd.bound,paid.quiet part,disabled,rx⟩
    · simpa [regs,copied] using (keep 5 (by decide) (by decide)).trans cmd.bp
    · simpa [regs,copied] using (keep 15 (by decide) (by decide)).trans cmd.base
    · simpa [regs,copied] using (keep 14 (by decide) (by decide)).trans cmd.bar
    · simpa [regs,copied] using bx
    · have bound := cmd.bound
      unfold LinkPoll.limit at bound
      rw [regs,copied,Vector.getElem_set_self]
      refine (loadedNat (z.cpu.GPR[3].setWidth 32) (by decide)).trans ?_
      rw [BitVec.toNat_setWidth,bx,Nat.mod_eq_of_lt (by omega)]
    · simp [regs,copied]
  exact ⟨⟨part.ready,part.frame.mono fun _ hp => hp.1,part.string,part.path⟩,path,hist,
    zero,rx,by simp [regs,copied,stack],.inr ⟨d,entry,queues.keep ctl.same,ctl.admin ret.watch.regs,
      clear 11 (by decide) (by decide),clear 12 (by decide) (by decide)⟩⟩

end Kernel.Proofs.Direct.NetRun.Early
