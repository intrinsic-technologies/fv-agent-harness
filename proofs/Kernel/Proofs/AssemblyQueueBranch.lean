import Kernel.Proofs.QueueBootDisableTx
import Kernel.Proofs.NicBarDisableBranch
import Kernel.Proofs.UserInstrX87EvenArith

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Proofs.Registry
open NicAdmin.Submit (ClearFrom)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {start i j l k h : Nat} {up : Bool}

theorem Returned.txFrame
    (ret : Returned w e sig b start h up i x j y) :
    Frame EgressRun.TxIndices x.cpu.external y.cpu.external := by
  apply ret.out.frame.mono
  intro p hp
  unfold EgressRun.TxIndices at hp
  have protected' := NicExec.protectedOfWorkspace (p := p) ret.out.ready.cpu.world
    (by unfold Window at hp; unfold Workspace; omega)
  change NicAdmin.Protected w p ∧ ¬ Window 0x123fe28 96 p ∧
    (¬ Window 0x123ff60 2 p ∧ p ≠ 0x123ff63) ∧
    ¬ Window 0x123fed8 64 p ∧ ¬ Window 0x62a9e0 2 p
  refine ⟨protected',?_,⟨?_,?_⟩,?_,?_⟩
  · unfold Window at *; omega
  · unfold Window at *; omega
  · intro hit
    have addr : p.toNat = 0x123ff63 := congrArg BitVec.toNat hit
    unfold Window at hp
    omega
  all_goals unfold Window at *; omega

theorem Returned.branchTx (ret : Returned w e sig b start h up k x l z)
    (cmd : Entered w e sig b start h up i a k x) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 4 l z
      (fun j y => Next w e sig b start h up l z j y ∧
        (y.cpu.RIP = 0x209331 → TxSame y.nic.dev z.nic.dev)) := by
  have stack : z.cpu.GPR[4] = 0x123fe90 := ret.out.sp
  by_cases bad : z.cpu.GPR[0].setWidth 32 = 0
  · have plan := fail (i := l) (sig := sig) hb.2.1 ret.out.ready ret.out.pc bad
    apply (plan.history.map (Q := PC.protect (Assembly.Tick w e sig b))
      (fun _ _ _ _ _ p => ⟨.nicRead p.1,p.2⟩)).weaken
    rintro j y ⟨path,_,part,pc,regs,code⟩
    obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb ret.history.tx ret.history.mac ret.zero path
      (part.path.map fun _ _ _ _ _ q => q.noTx)
    refine ⟨⟨part,path,hist,zero,part.rx ret.rx,by rw [regs,stack],.inl ⟨pc,code⟩⟩,?_⟩
    intro hit
    exact False.elim ((by decide : (0x208ed0 : Addr) ≠ 0x209331) (pc.symm.trans hit))
  obtain ⟨paid,queues,d,off⟩ := ret.accepted bad
  have plan := resume (i := l) (sig := sig) hb.2.1 ret.out.ready ret.out.pc bad
  apply (plan.history.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ p => ⟨.nicRead p.1,p.2⟩)).weaken
  rintro j y ⟨path,_,part,pc,regs⟩
  have ctl := (paid.state.throughQuiet part.path).1
  have clear := ret.armed.later.frame (acq ctl.mem)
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
  exact ⟨⟨⟨part.ready,part.frame.mono fun _ hp => hp.1,part.string,part.path⟩,path,hist,
    zero,rx,by simp [regs,copied,stack],.inr ⟨d,entry,queues.keep ctl.same,ctl.admin ret.watch.regs,
      clear 11 (by decide) (by decide),clear 12 (by decide) (by decide)⟩⟩,fun _ => .ofPersistent ctl.same⟩

end Kernel.Proofs.Direct.NicBar.LinkDisable
