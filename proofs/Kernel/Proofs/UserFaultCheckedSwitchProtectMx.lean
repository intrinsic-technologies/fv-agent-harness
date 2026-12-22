import Kernel.Proofs.UserFaultCheckedSwitchMxRule
import Kernel.Proofs.UserFaultCheckedSwitchPCRule
import Kernel.Proofs.UserFaultCheckedSwitchDispatch
import Kernel.Proofs.SysTransitionRetryGuarded
import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.UserFaultCheckedResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Retry RetryControl ControlStep AtRetryHandler
  procWord RetryBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

retry_mx SlotModel.SysTransition.Retry.guarded
retry_mx SlotModel.SysTransition.RetrySafe.ordinary

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {base a : PlatformState} {i : Fin 16} {sp : Addr} {P : Addr → Prop} {Q : View → Prop}
  {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem avoidSlotMx (h : AvoidCert P (Registry.PC.Site Registry.PC.Mx.Fixed) n x Q) :
    AvoidCert P SlotModel.Site n x Q := by
  induction h with
  | done ok => exact .done ok
  | issue site ip g safe _ ih => exact .issue site.original.site ip g safe ih

omit [Kernel.Proofs.NetworkConfig] in
theorem avoidPCMx (h : AvoidCert P (Registry.PC.Site Registry.PC.Mx.Fixed) n x Q) :
    Registry.PC.Cert Registry.PC.Mx.Fixed n x Q := by
  induction h with
  | done ok => exact .done ok
  | issue site ip g _ _ ih => exact .issue site ip g ih

def ProtectCursorMx (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
    Kept a c ∧ DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, AvoidCert P (Registry.PC.Site Registry.PC.Mx.Fixed) n x Q ∧ Direct.Matches x (view c)

theorem protectNormalMx (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (Registry.PC.protect (ControlStep P w e sig)) (Resume.Eligible sig)
      (ProtectCursorMx P w e a Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n j c ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) c) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : c.cpu.RIP = pc := mt.pc.trans hpc
    have cert := site.original.site
    obtain ⟨guard',eq⟩ := cert.stable mt guard
    obtain ⟨d,o,edge,ret,post,after,res,carry⟩ :=
      Trap.ordinary (op := op) h back clear (atSite.symm ▸ Trap.Site.ofSlot cert) guard'
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    refine ⟨n,d,o,rfl,edge,⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc stable (safe _)⟩,
      ⟨fun _ => atSite.symm ▸ cert.bytes.1,h.masked⟩⟩,fun bad => site.skip (atSite.symm.trans bad)⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        (ret.mxcsrOf site.original.stable).trans mx,_,cont _,(mt.apply _).trans res.ordinary⟩,carry⟩

theorem protectPausesMx (handler : Trap.Handler w e sig) (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (Registry.PC.protect (ControlStep P w e sig)) (Resume.Eligible sig)
      (ProtectCursorMx P w e a Q) (fun n => n = 0) := by
  rintro n j c ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  have no : Registry.PC.skip c :=
    fun eq => (avoidPCMx proof).next more (mt.pc.symm.trans eq)
  have before := SysTransition.guardControl (k := j) (w := w) (e := e) (a := a)
    (b := c) (P := P) (Q := Q) ⟨h,back,seg,keep,data,cache,x,avoidSlotMx proof,mt⟩ more
  obtain ⟨_,d,z,o,r,p⟩ := handler h seg (before.text h.core.priv) go
  refine ⟨_,z,Registry.PC.detour p.trip no ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      ((Trap.Interruption.leave p).mxcsr.trans (Trap.Interruption.enter p).mxcsr).trans mx,
      x,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨(Trap.Interruption.enter p).guarded stable,before⟩
  · exact ⟨(Trap.Interruption.leave p).guarded stable,Journal.mid p⟩

theorem protectFollowMx (handler : Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : AvoidCert P (Registry.PC.Site Registry.PC.Mx.Fixed) n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (Registry.PC.protect (ControlStep P w e sig)) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept a c ∧
        DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : ProtectCursorMx P w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := ProtectCursorMx P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (protectNormalMx stable)
    (protectPausesMx handler stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

theorem protectedRetryDispatchMx (he : EnvValid c6iMetalLayout e) (ready : Ready w e a)
    (backed : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a) (h : Retry i sp (view a))
    (small : (procWord i a.cpu.external 14).toNat < 34) :
    ∃ cost, 2 ≤ cost ∧ Resume.PlanCost e sig (Assembly.Slice.CheckedTick w e sig base) cost k a
      (fun l c => Span e sig (Registry.PC.protect (RetryControl w e sig)) k a l c ∧ k + cost ≤ l ∧
        Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        Kept a c ∧ DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        AtRetryHandler i sp (view a) (view c) ∧
        Frame (RetryAway sp) a.cpu.external c.cpu.external) := by
  have stable : ∀ p, RetryBytes p → Resume.StableByte w p :=
    fun _ hp => Inputs.stable ready.world (SysTransition.RetryBytes.input hp)
  obtain ⟨m,plan⟩ : ∃ m, Resume.PlanCost e sig (Registry.PC.protect (RetryControl w e sig)) (2+m) k a
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        Kept a c ∧ DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        AtRetryHandler i sp (view a) (view c) ∧
        Frame (RetryAway sp) a.cpu.external c.cpu.external) := by
    have first := protectFollowMx (k := k) (sig := sig) (Trap.handler he) ready backed seg stable
      (Registry.PC.RetryMx.Checked.SlotModel.SysTransition.Retry.guarded h) (.refl _)
    apply RunGuardCold.Cost.bindVariable first
    rintro j c ⟨rd,bc,sg,keep,data,cache,mx,y0,caller,mt0⟩
    have call := caller.actual mt0
    have nr : (SysTransition.number (view c)).toNat < 34 := by
      rw [call.nr]
      exact small
    obtain ⟨n,proof⟩ := Registry.PC.RetryMx.Checked.SlotModel.SysTransition.RetrySafe.ordinary
      call.toCaller nr
    have next := protectFollowMx (k := j) (sig := sig) (Trap.handler he) rd bc sg
      (fun _ hp => Inputs.stable rd.world (SysTransition.RetryBytes.input hp)) proof (.refl _)
    refine ⟨n,next.weaken ?_⟩
    rintro _ d ⟨rd',bc',sg',keep',data',cache',mx',y,hd,mt⟩
    have fr : Frame (fun p => ¬Window (sp-8).toNat 8 p) (view c).ram y.ram := by
      rw [hd.mem,SysTransition.pushed,call.spAt]
      refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ (fun _ hp lo hi => hp ⟨lo,hi⟩)
      rcases call.stackAddr with rfl | rfl <;> decide
    have away : Frame (RetryAway sp) a.cpu.external d.cpu.external := by
      refine (call.frame.mono ?_).trans ((fr.mono ?_).trans (mt.mem.mono fun _ hp => hp.1))
      · intro q hp
        refine ⟨hp.1,?_⟩
        have out := hp.2
        rcases call.stackAddr with rfl | rfl <;> unfold Window at * <;>
          simp only [BitVec.reduceSub,BitVec.reduceToNat] at * <;> omega
      · intro q hp
        have out := hp.2
        unfold Window at *
        omega
    exact ⟨rd',bc',sg',keep.trans keep',data.trans data',cache.trans cache',mx'.trans mx,
      call.handlerAt hd mt,away⟩
  exact ⟨2+m,Nat.le_add_right 2 m,(plan.history.map (Q := Assembly.Slice.CheckedTick w e sig base)
    fun _ _ _ _ _ hit => dispatchCheckedTick hit.1.1.1 hit.1.2)⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
