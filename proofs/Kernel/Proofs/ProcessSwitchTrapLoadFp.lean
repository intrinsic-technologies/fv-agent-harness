import Kernel.Proofs.ProcessSwitchTrapAfterFp
import Kernel.Proofs.ProcessSwitchRetryFp

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (StartDetail StartCheck)
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite)
open Registry.PC.Journal (kept kept_input)
open Kernel.Proofs.Direct.UserRun (TableFrame UserMemory)
open NetRun.DenialVisit (PassiveBytes)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c x : PlatformState} {v : Fin 16}

open Kernel.Proofs.Direct.ProcessSwitch (SavedSimd Simd)

theorem fxRestoreSimd (he : EnvValid c6iMetalLayout e) (hw : valid w) (ctx : Context w e b)
    (site : LoadSite v b) (image : FxState.ValidSlot b.cpu.external v) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 1 k b (fun _ c =>
      Context w e c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
      Frame Inputs b.cpu.external c.cpu.external ∧ c.cpu.RIP = 0x2074c4 ∧
      c.cpu.GPR = b.cpu.GPR ∧ FxState.ValidMXCSR c.cpu.MXCSR ∧
      ∀ z, SavedSimd v z b.cpu.external → Simd z c) := by
  have text : inText b.cpu.RIP := site.pc.symm ▸ FxState.restore_code.1
  refine installPausesAt (Trap.handler he) ctx.ready ctx.back ctx.segments text
    (fun eq => absurd (site.pc.symm.trans eq) (by decide))
    (by rw [site.pc]; decide) ?_
  intro j a _ path ha ba _ keep data caches ma hf clear
  have loc : a.cpu.RIP = 0x2074c0 := ma.pc.trans site.pc
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have src : a.cpu.GPR[7] = FxState.slot v := by rw [regs]; exact site.src
  have same : Frame (FxState.Save.region v) b.cpu.external a.cpu.external :=
    ma.ordinary.mem.mono fun _ hp => .inl (FxState.Save.region_workspace v hp)
  have valid := image.frame same
  obtain ⟨c,o,r⟩ := FxState.restore_live ha clear loc v src valid
  obtain ⟨start,eq,stable⟩ := Schedule.start_restore_action ha clear loc src valid r
  have back : UserRun.TrapBacked c.cpu.external := by
    apply Trap.Present.trap
    intro addr hp
    rw [stable addr (Trap.Inputs.stable ha.world hp)]
    exact Trap.Present.ofTrap ha.present ba addr hp
  have cs : c.cpu.CS = a.cpu.CS := (congrArg (·.CS) eq).trans (raised_segments (sig j) a).1
  have ss : c.cpu.SS = a.cpu.SS := (congrArg (·.SS) eq).trans (raised_segments (sig j) a).2
  have cache : Trap.Caches b c := caches.trans (cachesOf cs ss)
  have fr : Frame Inputs b.cpu.external c.cpu.external :=
    ma.ordinary.mem.trans (stable.mono fun _ hp => Inputs.stable hw hp)
  have dk : DataKept b c := data.trans ((DataKept.raise a (sig j)).trans (.fixed eq))
  have kc : Kept b c := keep.trans r.kept
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Direct.Inputs.tables hp
  refine ⟨c,o,r.edge,⟨.inl ⟨⟨start,.restore ha clear loc src valid⟩,clear⟩,
      stable.mono fun _ hp => Inputs.stable ha.world (kept_input hp),
      RunMac.BeforeStore.high start.log fun p v mem => by rw [r.stores] at mem; cases mem⟩,
    .clean ha clear (by rw [loc]; decide) stable r.stores,
    ⟨ctx.transfer r.ready back kc dk (cache.cs ctx.cs) (cache.stack ctx.ss) tables,kc,dk,cache,fr,
      r.pc,r.regs.trans regs,r.valid,fun _ saved =>
        (saved.frame same).restored ha clear loc src valid r.edge⟩,r.carry⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite LoadTarget InstallBytes Locals
  RootCall root_call_view owner_root_call_logged carry_prior)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.UserRun (TableFrame UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base b c x : PlatformState} {k j : Nat} {v : Fin 16} {fs ret : Addr}
  {a d : PlatformState} {o : StepObs}

open Kernel.Proofs.Direct.ProcessSwitch (SavedSimd Simd simdSpan trapSwitchSimd)
theorem restoreReachedSimd (he : EnvValid c6iMetalLayout e) (hw : valid w) (ctx : Context w e x)
    (loc : LoadSite v x) (dst : LoadTarget v fs x.cpu.external) (mem : UserMemory x.cpu.external)
    (gdt : WordAt x.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallStep w e sig v) 27 k x
      (fun l c => RestoreReached w e sig k x v fs l c ∧
        ∀ z, SavedSimd v z x.cpu.external → Simd z c) := by
  have stackIn : Inside Inputs 0x123ff18 8 := by direct_bounds
  refine ((fxRestoreSimd (k := k) (sig := sig) he hw ctx loc dst.image).history.map
    (Q := RunGuardCold.FaultInstallStep w e sig v) fun _ _ _ _ _ hit => .inl hit).bind (m := 26) ?_
  rintro j1 c1 ⟨p1,lo1,ctx1,keep1,_,_,fr1,pc1,regs1,valid1,load⟩
  have sp1 : c1.cpu.GPR[4] = 0x123ff18 := by rw [regs1]; exact loc.sp
  have word1 : memLoad c1.cpu.external 0x123ff18 64 = 0x201f90 :=
    (fr1.load (n := 64) stackIn).trans loc.word
  refine ((Direct.ProcessSwitch.AfterTrap.fxRetPhys (k := j1) (sig := sig) he hw ctx1 pc1 sp1 word1).history.map
    (Q := RunGuardCold.FaultInstallStep w e sig v) fun _ _ _ _ _ hit => .inl hit.phys).bind (m := 25) ?_
  rintro j2 c2 ⟨p2,lo2,ctx2,keep2,_,_,fr2,pc2,sp2,keepRegs2,mx2⟩
  have saved2 : Locals v c2.cpu.GPR := Locals.afterRet (by rw [regs1]; exact loc.saved) keepRegs2
  have fr : Frame Inputs x.cpu.external c2.cpu.external := fr1.trans fr2
  have ne : Schedule.current c2.cpu.external ≠ (slotNum v).setWidth 32 := by
    have rd : Inside Inputs 0x20d1f0 4 := SlotModel.currentSlot.mono fun _ hp => hp.input
    unfold Schedule.current
    rw [fr.load (n := 32) rd]
    exact dst.other
  have read : memLoad c2.cpu.external (fieldAddr v 728) 64 = c6iMetalLayout.slotPml4 v :=
    (fr.load (n := 64) ((InstallBytes.field v (off := 728) (len := 8)
      (by decide)).mono fun _ hp => hp.input)).trans dst.pml4
  have cert := RunGuardCold.parkOwnerCall (x := view c2) pc2 sp2 saved2 ne read
  have p12 := (p1.trans (p2.map fun _ _ _ _ _ step => step.phys)).map fun _ _ _ _ _ h => h.1
  have mem2 := InstallTick.memory p12 ctx.ready ctx2.ready (keep1.trans keep2) mem ctx2.back
  refine ((RunGuardCold.followRichPhys (k := j2) (sig := sig) he ctx2.ready ctx2.back ctx2.segments
    cert (.refl _)).history.map (Q := RunGuardCold.FaultInstallStep w e sig v)
    fun _ _ _ _ _ hit => .inl (RunGuardCold.FaultRichTick.install hit)).bind (m := 20) ?_
  rintro j3 c3 ⟨p3,lo3,ready3,back3,_,keep3,data3,caches3,mx3,y,call,mt⟩
  have rc : RootCall v (view c2) (view c3) := root_call_view call mt.ordinary
  have ctx3 := ctx2.transfer ready3 back3 keep3 data3 (caches3.cs ctx2.cs) (caches3.stack ctx2.ss)
    (rootCall_tables rc.frame)
  have sc : SurvivorCall w e v x c3 := ⟨ctx3,rc.pc,rc.sp,rc.src,rc.saved,rc.word,rc.owned,
    (keep1.trans keep2).trans keep3,
    (fr.mono fun _ hp => hp.input).trans (rc.frame.mono fun _ hp => ⟨hp.input,hp.2,hp.1.2.1⟩)⟩
  have q3 := p3.map fun _ _ _ _ _ h => InstallTick.ofRich h.1
  have mem3 := InstallTick.memory q3 ctx2.ready ready3 keep3 mem2 back3
  refine ((sc.switchPhys (k := j3) he hw dst.tables).history.map
    (Q := RunGuardCold.FaultInstallStep w e sig v) fun _ _ _ _ _ hit => .inr hit).bind (m := 18) ?_
  rintro j4 c4 ⟨p4,lo4,rooted,mx4,st4⟩
  have mem4 := memoryStable hw mem3 st4 rooted.ctx.ready.backed
  have tab4 : TableFrame c3 c4 := st4.mono fun _ hp => descriptors_stable hw hp
  apply ((Direct.ProcessSwitch.AfterTrap.segsPhys (k := j4) (sig := sig) he rooted dst).history.map
    (Q := RunGuardCold.FaultInstallStep w e sig v) fun _ _ _ _ _ hit => .inl hit.phys).weaken
  rintro l f ⟨p5,lo5,loaded,keep5,mx5⟩
  have q5 := p5.map (Q := InstallTick w e sig) fun _ _ _ _ _ h => h.phys.1
  have mem5 := InstallTick.memory q5 rooted.ctx.ready loaded.ctx.ready keep5.kept mem4
    loaded.ctx.back
  have tab : TableFrame x f := (((InstallTick.tablesSpan p12).trans
    (InstallTick.tablesSpan q3)).trans tab4).trans (InstallTick.tablesSpan q5)
  have ret := simdSpan p2 fun edge hit => hit.simd edge
  have callFp := simdSpan p3 fun _ hit => hit.1.1.1.1.simd
  have switchFp := simdSpan p4 fun edge hit => trapSwitchSimd hit.root.1.1.1 edge
  have setup := simdSpan p5 fun edge hit => hit.simd edge
  refine ⟨?_,fun z saved =>
    ((((load z saved).trans ret).trans callFp).trans switchFp).trans setup⟩
  refine ⟨⟨j2,c2,j3,c3,j4,c4,by omega,p12,lo3,p3.map fun _ _ _ _ _ h => h.1,lo4,
    p4.map fun _ _ _ _ _ h => h.root,lo5,q5,rooted⟩,loaded,mem5,tab.gdt gdt,?_⟩
  rw [mx5,mx4,mx3,mx2]
  exact valid1

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
