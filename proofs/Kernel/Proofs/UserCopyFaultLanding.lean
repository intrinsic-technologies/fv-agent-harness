import Kernel.Proofs.UserCopyFaultSite
import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.UserCopyScanPlan
import Kernel.Proofs.UserFaultLeafTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open CopyGuard (WithNoEntry NoEntry)
open Kernel.Proofs.Registry.PC.FaultLeaf (Keep)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k n : Nat} {a b c : PlatformState} {o : StepObs} {x : View} {Q : View → Prop}

def LandingCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
    DataKept b c ∧ Trap.Caches b c ∧
      ∃ x, Kernel.Proofs.CopyFault.Kernel.Proofs.Registry.PC.FaultLeaf.Landing n x Q ∧ Trap.Matches x (view c)

theorem checkedDetour {z : Bool} {r : StepObs} {d : PlatformState}
    (p : Trap.Pause z w e sig k a d c o r) (ip : inText a.cpu.RIP) (no : Registry.PC.skip a)
    (other : NoEntry a.cpu.RIP) :
    Resume.Detour e sig (WithNoEntry (LeafStep w e sig)) k a (k+2) c := by
  have mid : RunControl d := by
    refine ⟨fun _ => ?_,?_⟩
    · rw [p.trip.delivery.rip]; unfold inText; decide
    · rw [p.enter.cpu]; exact RunNmi.enter_masked e (raiseSignal (sig k) a)
  have away : NoEntry d.cpu.RIP := by
    rw [p.trip.delivery.rip]; unfold NoEntry; decide
  have skip : Registry.PC.skip d := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  exact p.trip.detour
    ⟨⟨⟨leafPause p.before.world (.enter p) ⟨fun _ => ip,p.before.masked⟩,other.1⟩,no⟩,other⟩
    ⟨⟨⟨leafPause p.before.world (.leave p) mid,away.1⟩,skip⟩,away⟩

theorem checkedNormal :
    Resume.Normal e sig (WithNoEntry (LeafStep w e sig)) (Resume.Eligible sig) (LandingCursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.original.1.1.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      Trap.ordinary (op := op) h ba clear (atSite.symm ▸ site.original.1.1) guard'
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have log := issue.guarded svc (leafStable h.world) (safe _)
    have rows : SysTransition.NoRowChange a c := by
      refine .issue h clear (log.2.mono fun _ hp => leafRow hp) ?_
      rw [SysTransition.StoresAvoid,issue.log]
      exact fun q v mem row => (safe _).2 q v mem (leafRow row)
    have ctl : RunControl a := ⟨fun _ => atSite.symm ▸ site.original.1.1.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,log.1,log.2.mono fun _ hp => .inl (.inl hp)⟩,
        ret.mxcsrOf site.original.1.2,ctl⟩,log.2,rows⟩,atSite ▸ site.original.2.1⟩,
        fun hit => site.skip (atSite.symm.trans hit)⟩,atSite ▸ site.original.2.noEntry⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

theorem checkedPauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (WithNoEntry (LeafStep w e sig)) (Resume.Eligible sig) (LandingCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have ip : inText a.cpu.RIP ∧ Registry.PC.skip a ∧ NoEntry a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨atSite.symm ▸ site.original.1.1.bytes.1,fun hit => site.skip (atSite.symm.trans hit),
        atSite ▸ site.original.2.noEntry⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip.1 go
  exact ⟨_,c,checkedDetour p ip.1 ip.2.1 ip.2.2,
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followCheckedLeaf (handler : Trap.Handler w e sig) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Kernel.Proofs.CopyFault.Kernel.Proofs.Registry.PC.FaultLeaf.Landing n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (WithNoEntry (LeafStep w e sig)) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
        DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : LandingCursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := LandingCursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start checkedNormal (checkedPauses handler) id (fun step => step)
    (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,kept,data,cache,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,bc,sc,kept,data,cache,y,result,my⟩

theorem unshadowChecked (h : Checked e sig (WithNoEntry (LeafStep w e sig)) k b c o) :
    WithNoEntry (LeafLand w e sig) k b c o := by
  rcases h with ⟨s,away⟩ | ⟨mask,edge,s,away⟩
  · exact ⟨unshadowLeaf (.inl s),away⟩
  · exact ⟨unshadowLeaf (.inr ⟨mask,edge,s⟩),away⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Protection (LeafLand)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {i : Fin 16}
  {b : PlatformState}

theorem checkedUserPlan (ctx : Context w e b) (h : UserRun.Trap i b) (sv : UserRun.UserSaved b) :
    ∃ v, UserFault.Hardware v ∧
      Resume.PlanCost e sig (CopyGuard.WithNoEntry (LeafLand w e sig)) (cost v) k b (fun _ c => Dispatched w e i v b c) := by
  obtain ⟨v,hv,proof⟩ := Kernel.Proofs.CopyFault.Kernel.Proofs.Registry.PC.FaultLeaf.Land.SlotModel.TrapLanding.Protection.user sv
  have ready := ctx.ready h
  have work := Protection.followCheckedLeaf (k := k) (sig := sig) (Trap.handler ctx.env)
    ready h.memory.trap (segments h) proof (Trap.Matches.refl _)
  have physical := (Masked.ofReady ready).plan (cost_pos v) work
  refine ⟨v,hv,?_⟩
  apply (physical.map (Q := CopyGuard.WithNoEntry (LeafLand w e sig)) fun _ _ _ _ _ p => Protection.unshadowChecked p).weaken
  rintro _ c ⟨post,back,sc,keep,data,cache,y,result,mt⟩
  have done := result.matches mt
  have ss : c.cpu.SS = b.cpu.SS :=
    TrapStack.preserve (b := normalized b) h.ss cache
  have tables := done.tables
  have image := h.image
  have same : DataKept b c := ⟨data.ds,data.es,data.fs,data.gs,data.debugctl⟩
  have kept : Kept b c := ⟨⟨keep.regs.registers,keep.regs.pat,keep.regs.deft,keep.regs.fixed,
    keep.regs.base,keep.regs.mask,keep.regs.mxcsrMask⟩,keep.tables⟩
  refine ⟨post,back,sc,cache.cs h.cs,ss,?_,kept,same,same.segments h.segments,
    kept.root.trans h.root,h.system.transfer kept.regs,?_,h.memory.holes.keep tables,done⟩
  · unfold TrapStack
    rw [ss]
    exact h.ss
  · exact ⟨image.boot.frame tables,image.devices.frame tables,
      fun s => (image.slots s).frame (tables.mono (UserState.pages_area s)),post.tables.installed⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {P : Addr → Prop}
  {k n : Nat} {a b c : PlatformState} {o : StepObs} {Q : View → Prop}

theorem followCheckedMx {x : View} (handler : Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : AvoidCert P CopyGuard.OtherSite n x Q)
    (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (CopyGuard.WithNoEntry (MxOther P w e sig)) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ Kept a c ∧
        DataKept a c ∧ Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  refine (CopyGuard.followTrap handler h back seg stable (CopyGuard.otherSites proof) mt).map ?_
  intro _ _ _ _ _ step
  exact ⟨⟨⟨step.1.control.1,step.1.rx,step.1.stores⟩,step.1.control.2⟩,step.2⟩

end Kernel.Proofs.Direct.SlotModel.Trap

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

copy_plain_replay Kernel.Proofs.CopyFault [
  Kernel.Proofs.Direct.SlotModel.Trap.followMxOther => Kernel.Proofs.Direct.SlotModel.Trap.followCheckedMx,
  Kernel.Proofs.Direct.SlotModel.TrapLanding.leafUserPlan => Kernel.Proofs.Direct.SlotModel.TrapLanding.checkedUserPlan
] in
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.Context.leafCall
  Kernel.Proofs.Direct.RunGuardCold.registeredTrapLeaf
