import Kernel.Proofs.ProcessSwitchImageVmFront

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.ExecFrames
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExecRoute)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open Kernel.Proofs.Direct.SlotModel.HighCert (ExecTickS)
open Kernel.Proofs.KernelObjects.ElfLoader (elfSrcSize)
open Kernel.Proofs.KernelObjects.Ramfs (inoSize)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View} {m : Ram}

variable [Kernel.Proofs.NetworkConfig]

private theorem sourceSlots (hw : valid w) (slot : i ≠ 0)
    (path : Span e sig (ExecTickS w e sig) j a k c) :
    Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external := by
  refine path.fold (fun _ d => Frame (c6iMetalLayout.slotRange i).contains
    a.cpu.external d.cpu.external) (.refl _) ?_
  intro _ _ _ _ prev _ hit
  exact prev.trans ((ProcessSwitch.VmImage.beforeStep (i := 0) hw (.inl hit)).slot i slot)

private theorem validateSlots (mem : restricted w c.cpu.external) (he : EnvValid c6iMetalLayout e)
    (route : ExecRoute i (view a) u) (slot : i ≠ 0) (sel : SlotModel.Selected w e i c)
    (back : FlowCert.DmaBacked c.cpu.external)
    (mt : Matches z (view c)) (stable : Frame (Resume.StableByte w) z.ram c.cpu.external)
    (small : n < 256) (other : n ≠ 2) (h : AtValidate u.regs m n z)
    (args : ExecArgs m) (fr : Frame PreKept (ProcessRun.execStack u.regs u.ram) m)
    (src : ∀ y : View, y.ram = z.ram → SlotModel.FsRun.Read.Source w y n)
    (size : elfSrcSize z.ram 0x123fec0 = inoSize z.ram n) :
    Resume.PlanCost e sig (PreCheckS i w e sig) (ProcRecovery.Validate.validateCost z n + 3)
      k c (fun t x => PreDecision w e i u t x ∧
        Frame (c6iMetalLayout.slotRange i).contains c.cpu.external x.cpu.external) := by
  have hw := sel.ready.world
  have high := LoaderBoundary.Matches.toHigh hw (.ofStable hw mt stable) stable
  have run := sel.validatePhysS (k := k) (sig := sig) he back high stable h src size
  apply (validationCarry mem sel slot run).bind (m := 3)
  rintro l d ⟨⟨_,_,_,_,y,out,my,sy⟩,next,dma⟩
  have kept : Frame (c6iMetalLayout.slotRange i).contains c.cpu.external d.cpu.external := by
    intro p hp
    have safe := (SlotModel.NanoTime.slot_outside hw i p hp).1
    have low := (UserState.slot_high hp).1
    have off : ProcRecovery.Validate.ExecKeep p := by
      left
      unfold ExecPreScratch Window
      omega
    exact (sy p safe).trans ((out.frame p off).trans (stable p safe).symm)
  have tail := afterValidateS (k := l) (sig := sig) he route next dma small other h args fr out
    my.direct sy
  apply (tail.history.map (Q := PreCheckS i w e sig) fun _ _ _ _ _ step => .inl step).weaken
  rintro _ _ ⟨steps,_,result⟩
  exact ⟨result,kept.trans (sourceSlots hw slot steps)⟩

theorem decision (he : EnvValid c6iMetalLayout e) (handler : SlotModel.KernelHandler w e sig)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : SlotModel.SysTransition.IssuedCall w e sig b j i n ip)
    (mem : restricted w (traceWith e sig b (j+1)).cpu.external)
    (pre : Span e sig (SlotModel.SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : SlotModel.SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (nr : regRax (traceWith e sig b j).cpu = 23) (cap : ¬ Assembly.Slice.ExecClosed i (traceWith e sig b) j) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PreCheckS i w e sig) cost k a
      (fun l d => PreResult w e i a l d ∧
        Frame (c6iMetalLayout.slotRange i).contains a.cpu.external d.cpu.external) := by
  have hw := ent.selected.ready.world
  have res := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have pool := (BootLayout.resourcePidSpan hw res.1 res.2 pre).1.pool
  have prefixSteps : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1)
      (traceWith e sig b (j+1)) k a := pre.map fun _ _ _ _ _ hit => .inl hit
  have hm : restricted w a.cpu.external :=
    prefixSteps.fold (fun _ d => restricted w d.cpu.external) mem
      fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨t,pos,run⟩ := dispatchSourcePlanS he handler src call mem pre ent nr cap
  suffices ∃ d, Resume.PlanCost e sig (PreCheckS i w e sig) (t+d) k a
      (fun l x => PreResult w e i a l x ∧
        Frame (c6iMetalLayout.slotRange i).contains a.cpu.external x.cpu.external) by
    obtain ⟨d,plan⟩ := this
    exact ⟨t+d,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable (run.history.map (Q := PreCheckS i w e sig)
    fun _ _ _ _ _ hit => Or.inl hit)
  rintro l x ⟨path,_,u,route,tabs,slot,sel,dma,z,mt,stable,branch⟩
  have before := sourceSlots hw slot path
  rcases branch with ⟨v,fail,nb,kept⟩ | ⟨p,r,small,other,entry,args,_,kept⟩
  · exact ⟨0,.here ⟨⟨u,route,tabs,slot,sel,dma,.inl ⟨z,v,mt,fail,nb,kept⟩⟩,before⟩⟩
  have full := validatorPool hw pool (path.map fun _ _ _ _ _ hit => hit.old) stable hm
  obtain ⟨source,size⟩ := validatorSource hw tabs full kept small other entry
  have plan := validateSlots (k := l) (sig := sig) (PreCheckS.memory hw hm path) he route slot sel dma
    mt stable small other entry args kept source size
  exact ⟨_,plan.weaken fun out => ⟨⟨u,route,tabs,slot,out.1⟩,before.trans out.2⟩⟩

end Harness.Proofs.ProcessWorkspace.StartView.ExecFrames
