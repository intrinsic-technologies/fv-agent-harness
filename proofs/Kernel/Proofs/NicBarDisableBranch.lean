import Kernel.Proofs.NicBarDisableRun
import Kernel.Proofs.DmaRunMarkers
import Kernel.Proofs.NicBarDisableBegin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Proofs.Registry
open NicAdmin.Submit (ClearFrom)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Next (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start h : Nat) (up : Bool) (i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  part : LinkPoll.Part w e sig i x j y
  path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y
  history : RxHistory w e sig b i x j y
  zero : FlagZero (traceWith e sig b) j
  rx : RunService.BootRx e sig b j y
  sp : y.cpu.GPR[4] = 0x123fe90
  outcome : (y.cpu.RIP = 0x208ed0 ∧ memLoad y.cpu.external 0x62a9dc 32 = 3) ∨
    (∃ d, LinkDrain.Begin w e sig b start d h up j y ∧ LinkDrain.Queues y ∧
      AdminRegs y.nic.cfg y.cpu.external ∧ DmaRun.Markers y.cpu.external)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {start i j l k h : Nat} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem acq (mem : Frame adminMemory x.cpu.external y.cpu.external) :
    Frame DmaRun.AcqArea x.cpu.external y.cpu.external := by
  apply mem.mono
  intro p hp
  right
  change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
  unfold Window
  omega

theorem Returned.branch (ret : Returned w e sig b start h up k x l z)
    (cmd : Entered w e sig b start h up i a k x) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 4 l z
      (Next w e sig b start h up l z) := by
  have stack : z.cpu.GPR[4] = 0x123fe90 := ret.out.sp
  by_cases bad : z.cpu.GPR[0].setWidth 32 = 0
  · have plan := fail (i := l) (sig := sig) hb.2.1 ret.out.ready ret.out.pc bad
    apply (plan.history.map (Q := PC.protect (Assembly.Tick w e sig b))
      (fun _ _ _ _ _ p => ⟨.nicRead p.1,p.2⟩)).weaken
    rintro j y ⟨path,_,part,pc,regs,code⟩
    obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb ret.history.tx ret.history.mac ret.zero path
      (part.path.map fun _ _ _ _ _ q => q.noTx)
    exact ⟨part,path,hist,zero,part.rx ret.rx,by rw [regs,stack],.inl ⟨pc,code⟩⟩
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
  exact ⟨⟨part.ready,part.frame.mono fun _ hp => hp.1,part.string,part.path⟩,path,hist,
    zero,rx,by simp [regs,copied,stack],.inr ⟨d,entry,queues.keep ctl.same,ctl.admin ret.watch.regs,
      clear 11 (by decide) (by decide),clear 12 (by decide) (by decide)⟩⟩

end Kernel.Proofs.Direct.NicBar.LinkDisable
