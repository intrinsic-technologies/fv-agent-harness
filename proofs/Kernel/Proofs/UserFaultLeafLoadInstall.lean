import Kernel.Proofs.UserFaultLeafBad
import Kernel.Proofs.UserFaultLeafKnown
import Kernel.Proofs.RunGuardPhysicalReapSaved
import Kernel.Proofs.AssemblyServiceCut
import Kernel.Proofs.UserFaultLeafInstallSegs

variable [Kernel.Proofs.NetworkConfig]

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
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base b c x : PlatformState} {k j : Nat} {v : Fin 16} {fs ret : Addr}
  {a d : PlatformState} {o : StepObs}

theorem restoreReachedPhys (he : EnvValid c6iMetalLayout e) (hw : valid w) (ctx : Context w e x)
    (loc : LoadSite v x) (dst : LoadTarget v fs x.cpu.external) (mem : UserMemory x.cpu.external)
    (gdt : WordAt x.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallStep w e sig v) 27 k x (RestoreReached w e sig k x v fs) := by
  have stackIn : Inside Inputs 0x123ff18 8 := by direct_bounds
  refine ((fxRestorePhys (k := k) (sig := sig) he hw ctx loc dst.image).history.map
    (Q := RunGuardCold.FaultInstallStep w e sig v) fun _ _ _ _ _ hit => .inl hit).bind (m := 26) ?_
  rintro j1 c1 ⟨p1,lo1,ctx1,keep1,_,_,fr1,pc1,regs1,valid1⟩
  have sp1 : c1.cpu.GPR[4] = 0x123ff18 := by rw [regs1]; exact loc.sp
  have word1 : memLoad c1.cpu.external 0x123ff18 64 = 0x201f90 :=
    (fr1.load (n := 64) stackIn).trans loc.word
  refine ((fxRetPhys (k := j1) (sig := sig) he hw ctx1 pc1 sp1 word1).history.map
    (Q := RunGuardCold.FaultInstallStep w e sig v) fun _ _ _ _ _ hit => .inl hit).bind (m := 25) ?_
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
  have p12 := (p1.trans p2).map fun _ _ _ _ _ h => h.1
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
  apply ((segsPhys (k := j4) (sig := sig) he rooted dst).history.map
    (Q := RunGuardCold.FaultInstallStep w e sig v) fun _ _ _ _ _ hit => .inl hit).weaken
  rintro l f ⟨p5,lo5,loaded,keep5,mx5⟩
  have q5 := p5.map fun _ _ _ _ _ h => h.1
  have mem5 := InstallTick.memory q5 rooted.ctx.ready loaded.ctx.ready keep5.kept mem4
    loaded.ctx.back
  have tab : TableFrame x f := (((InstallTick.tablesSpan p12).trans
    (InstallTick.tablesSpan q3)).trans tab4).trans (InstallTick.tablesSpan q5)
  refine ⟨⟨j2,c2,j3,c3,j4,c4,by omega,p12,lo3,p3.map fun _ _ _ _ _ h => h.1,lo4,
    p4.map fun _ _ _ _ _ h => h.root,lo5,q5,rooted⟩,loaded,mem5,tab.gdt gdt,?_⟩
  rw [mx5,mx4,mx3,mx2]
  exact valid1

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceCut)
open SlotModel.Schedule (stateWord LoadSite InstallBytes)
open SlotModel.SysTransition (SavedFrame)
open SlotModel.FaultDispatch (RestorePoint Context)
open Schedule (procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b z : PlatformState} {q : Nat} {v : Fin 16} {ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem SavedFrame.install {p : Addr} (hp : SavedFrame 0 p) : InstallBytes p := by
  have inp := hp.input
  have zero : (0 : Fin 16).val = 0 := rfl
  unfold SavedFrame Window at hp
  rw [procTF_nat,zero] at hp
  refine ⟨⟨inp,?_,?_⟩,?_⟩ <;> unfold Window <;> omega

theorem WaitingScan.installLocal (h : WaitingScan w e sig b q z none ret)
    (ctx : Context w e z) (loc : LoadSite v z) (outer : memLoad z.cpu.external 0x123ff48 64 = ret)
    (active : stateWord z.cpu.external v = 1)
    (svc : ServiceCut (traceWith e sig b) q) (ready : RankedVisitInputs z) :
    Resume.PlanCost e sig (Known (FaultInstallStep w e sig v)) 27 q z (fun l f =>
      RestorePoint w e sig b q z v ret l f ∧ ServiceCut (traceWith e sig b) l ∧
        RankedVisitInputs f) := by
  have hb := h.boot
  have gdt := h.common.tables.gdt (UserInstr.placeholder_boot hb)
  have plan := SlotModel.Schedule.carry_prior
    (SlotModel.FaultDispatch.restoreReachedPhys (k := q) (sig := sig) hb.2.1 hb.1 ctx loc
      (h.loadTarget active) h.common.memory gdt).history h.prior
  refine (plan.map (Q := Known (FaultInstallStep w e sig v))
    fun _ _ _ _ _ s => ⟨s,.inl (installEnd s)⟩).weaken ?_
  rintro l f ⟨⟨path,lo,r⟩,pr⟩
  obtain ⟨cov,act,_⟩ := path.traced h.actual h.covered
  have word : memLoad f.cpu.external 0x123ff48 64 = ret :=
    (r.loaded.frame.load (n := 64) InstallBytes.outer).trans outer
  have typed := path.map fun _ _ _ _ _ s => FaultInstallStep.restore s
  have p : RestorePoint w e sig b q z v ret l f :=
    ⟨typed.map fun _ _ _ _ edge hit => hit.checked edge,typed,lo,r,word,pr,cov,act⟩
  have guarded := path.map fun _ _ _ _ edge s => (installFacts.check (b := b) hb.1 edge s).2
  have roles : Frame ProcessRun.RoleBytes z.cpu.external f.cpu.external :=
    r.loaded.frame.mono fun _ hp => ReapStable.install (.inr (.inl hp))
  have saved : Frame (SavedFrame 0) z.cpu.external f.cpu.external :=
    r.loaded.frame.mono fun _ hp => SavedFrame.install hp
  exact ⟨p,(ServiceRoles.frame roles).kernel svc h.actual h.covered path (fun s => installEnd s) saved,
    ready.after (r.loaded.endpoint hb h.actual guarded)⟩

end Kernel.Proofs.Direct.RunGuardCold
