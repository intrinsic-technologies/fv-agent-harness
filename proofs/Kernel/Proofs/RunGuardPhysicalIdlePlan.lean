import Kernel.Proofs.RunGuardPhysicalScanPlan
import Kernel.Proofs.RunGuardEarlyTx

namespace Kernel.Proofs.Direct.RunGuardCold.ScanLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (Ready KernelState)
open SlotModel.FaultDispatch (Context boot_idle)
open SlotModel.Schedule (IdlePoll IdleOutside skipWord stateWord roundCost scanFirst)
open SlotModel.SysTransition (ControlStep RestoreRoot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {ret : Addr} {o : StepObs}

structure EmptyAt (ret : Addr) (x : PlatformState) : Prop where
  poll : IdlePoll ret (view x)
  root : RestoreRoot x.cpu.external none
  empty : ∀ v, skipWord x.cpu.external v

theorem EmptyAt.next (p : EmptyAt ret x) (poll : IdlePoll ret (view y))
    (fr : Frame IdleOutside x.cpu.external y.cpu.external) : EmptyAt ret y := by
  refine ⟨poll,p.root.idle fr,?_⟩
  intro v
  unfold skipWord
  rw [stateWord.idle fr]
  exact p.empty v

variable [Kernel.Proofs.NetworkConfig]

theorem EmptyAt.trapPlan (p : EmptyAt ret x) (he : EnvValid c6iMetalLayout e)
    (hw : valid w) (ctx : Context w e x) :
    Resume.PlanCost e sig (TrapTick kept w e sig)
      (16 + roundCost 0 x.cpu.external 16 0 + (10 + 4)) k x
      (fun _ y => Context w e y ∧ SlotModel.Kept x y ∧
        Frame IdleOutside x.cpu.external y.cpu.external ∧ EmptyAt ret y) := by
  have cert := vacant p.poll (scanFirst.none p.root.cur) p.empty
  apply (followTrap (sig := sig) (k := k) (SlotModel.Trap.handler he) ctx.ready ctx.back
    ctx.segments (fun _ hp => Inputs.stable hw (input hp)) cert (.refl _)).weaken
  rintro _ y ⟨ready,back,_,keep,data,cache,_,_,⟨out,fr⟩,mt⟩
  have outside := fr.trans (mt.mem.mono fun _ hp => hp.1)
  exact ⟨ctx.transfer ready back keep data (cache.cs ctx.cs) (cache.stack ctx.ss)
    (outside.mono fun _ hp => boot_idle hp),keep,outside,p.next (out.matched mt) outside⟩

theorem EmptyAt.kernelPlan (p : EmptyAt ret x) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (kernel : KernelState x) :
    Resume.PlanCost e sig (KernelTick kept w e sig)
      (16 + roundCost 0 x.cpu.external 16 0 + (10 + 4)) k x
      (fun _ y => Ready w e y ∧ KernelState y ∧ SlotModel.Kept x y ∧
        Frame IdleOutside x.cpu.external y.cpu.external ∧ EmptyAt ret y) := by
  have cert := vacant p.poll (scanFirst.none p.root.cur) p.empty
  apply (followKernel (sig := sig) (k := k) (SlotModel.kernelHandler he) ready kernel
    (fun _ hp => input hp) cert (.refl _)).weaken
  rintro _ y ⟨after,seg,keep,_,_,_,⟨out,fr⟩,mt⟩
  have outside := fr.trans (mt.mem.mono fun _ hp => hp.1)
  exact ⟨after,seg,keep,outside,p.next (out.matched mt) outside⟩

theorem TrapTick.small (t : TrapTick kept w e sig k x y o) :
    ControlStep Registry.PC.Journal.kept w e sig k x y o := by
  obtain ⟨⟨step,safe,fr⟩,ctrl⟩ := t.control.1.1
  exact ⟨⟨step,safe,fr.mono fun _ hp => .inl hp⟩,ctrl⟩

theorem trapPoll (h : Vacant w e sig b k x) (poll : IdlePoll ret (view x)) :
    Resume.PlanCost e sig (TrapTick kept w e sig)
      (16 + roundCost 0 x.cpu.external 16 0 + (10 + 4)) k x
      (fun l y => Vacant w e sig b l y ∧ IdlePoll ret (view y)) := by
  have p : EmptyAt ret x := ⟨poll,h.root,h.empty⟩
  apply (p.trapPlan (sig := sig) (k := k) h.boot.2.1 h.boot.1 h.ctx).history.weaken
  rintro l y ⟨path,_,ctx,keep,fr,again⟩
  exact ⟨h.advance (path.map fun _ _ _ _ _ s => s.small) ctx keep fr,again.poll⟩

theorem kernelPoll (h : KernelVacant w e sig b k x) (poll : IdlePoll 0x2071d0 (view x)) :
    Resume.PlanCost e sig (KernelTick kept w e sig)
      (16 + roundCost 0 x.cpu.external 16 0 + (10 + 4)) k x (RejectedPoll w e sig b) := by
  have p : EmptyAt 0x2071d0 x := ⟨poll,h.root,h.empty⟩
  apply (p.kernelPlan (sig := sig) (k := k) h.boot.2.1 h.ready h.kernel).history.weaken
  rintro l y ⟨path,_,ready,seg,keep,fr,again⟩
  exact ⟨h.advance (path.map fun _ _ _ _ _ s => s.logged) ready seg keep fr,again.poll⟩

theorem EmptyAt.loop (p : EmptyAt ret x) (he : EnvValid c6iMetalLayout e)
    (hw : valid w) (start : Context w e x ∨ Ready w e x ∧ KernelState x) :
    Resume.PrefixPlan e sig (fun _ a _ _ => a.cpu.CPL = 0) k x (fun _ _ => False) := by
  let I : Resume.Post := fun _ y => EmptyAt ret y ∧ (Context w e y ∨ Ready w e y ∧ KernelState y)
  refine Resume.PrefixPlan.loop I ⟨p,start⟩ ?_
  rintro j a ⟨cur,ctx | ⟨ready,seg⟩⟩
  · have path := (cur.trapPlan (sig := sig) (k := j) he hw ctx).history
    apply (path.map (Q := fun _ a _ _ => a.cpu.CPL = 0)
      (fun _ _ _ _ _ s => s.small.1.1.priv.1)).toPrefix.weaken
    rintro _ _ ⟨_,lo,next,_,_,again⟩
    exact .inr ⟨by omega,again,.inl next⟩
  · have path := (cur.kernelPlan (sig := sig) (k := j) he ready seg).history
    apply (path.map (Q := fun _ a _ _ => a.cpu.CPL = 0)
      (fun _ _ _ _ _ s => s.kernel.priv.1)).toPrefix.weaken
    rintro _ _ ⟨_,lo,after,kernel,_,_,again⟩
    exact .inr ⟨by omega,again,.inr ⟨after,kernel⟩⟩

theorem EmptyAt.seen (p : EmptyAt ret (traceWith e sig b k)) (hb : Booted pin w e b)
    (start : Context w e (traceWith e sig b k) ∨
      Ready w e (traceWith e sig b k) ∧ KernelState (traceWith e sig b k)) :
    ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3 := by
  apply Classical.byContradiction
  intro none
  have pre : Console.PreUser (traceWith e sig b) (k+1) :=
    fun j lo user => none ⟨j,Nat.le_of_lt_succ lo,user⟩
  obtain ⟨alt,i,same,_,bound,first⟩ := NetRun.firstBeyond hb pre
  have eq : traceWith e alt b k = traceWith e sig b k := (same.state (Nat.le_succ k)).symm
  have le : k ≤ i := Nat.le_trans (Nat.le_succ _) bound
  have priv := (p.loop (k := k) (sig := alt) hb.2.1 hb.1 start).checked
    (fun h => h) eq (first.covered.mono le) le
  rw [first.1] at priv
  contradiction

open Assembly.Slice (StrongTick CheckedRest)

theorem TrapTick.checks {P : Addr → Prop} (t : TrapTick P w e sig k x y o) (hw : valid w) :
    StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o := by
  obtain ⟨⟨step,safe,_⟩,ctrl⟩ := t.control.1.1
  exact ⟨⟨CheckedRest.ofQuiet ⟨SlotModel.FaultDispatch.dispatchCheckedTick step ctrl,
    safe,step.live.quiet.2.2⟩,RunIngress.PairedAll.any (.inl (.inr (.inl step)))⟩,
    ⟨.trap step,.trap hw step,safe.cpu,safe.skip.flag⟩⟩

theorem KernelTick.checks {P : Addr → Prop} (t : KernelTick P w e sig k x y o) (hw : valid w) :
    StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o :=
  ⟨StrongTick.ofKernel (SlotModel.ControlledKernel.checked ⟨t.kernel,t.control⟩ b) t.kernel t.safe,
    RunService.GuardedCpu.kernel hw t.kernel t.safe⟩

theorem seenVacant (h : EmptyPoll w e sig b k (traceWith e sig b k)) :
    ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3 := by
  obtain ⟨v,ret,poll⟩ := h
  have p : EmptyAt ret (traceWith e sig b k) := ⟨poll,v.root,v.empty⟩
  exact p.seen v.boot (.inl v.ctx)

theorem seenRejected (h : RejectedPoll w e sig b k (traceWith e sig b k)) :
    ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3 := by
  have p : EmptyAt 0x2071d0 (traceWith e sig b k) := ⟨h.2,h.1.root,h.1.empty⟩
  exact p.seen h.1.boot (.inr ⟨h.1.ready,h.1.kernel⟩)

end Kernel.Proofs.Direct.RunGuardCold.ScanLog
