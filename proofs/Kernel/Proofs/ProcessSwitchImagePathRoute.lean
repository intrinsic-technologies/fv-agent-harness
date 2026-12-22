import Kernel.Proofs.ProcessSwitchImagePathSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Path
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall PidStep OutsideCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (HistKept FreshKeep FreshKeepW Replied)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k l n m cost : Nat} {i v : Fin 16} {ip r : Addr}

def Stop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (l : Nat) : Prop :=
  ¬ Step w e sig i l (traceWith e sig b l) (traceWith e sig b (l+1)) (obsWith e sig b l)

def Cut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (j l : Nat) : Prop :=
  ∃ k a r, j < k ∧ k ≤ l ∧ AnswerReady w e sig b (UserResources w) i r k a ∧
    Span e sig (Step w e sig i) (j+1) (traceWith e sig b (j+1)) k a ∧
    (∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external a.cpu.external) ∧
    ∀ v, v ≠ i → Frame (SlotModel.Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external a.cpu.external

def OpenCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (j l : Nat) : Prop :=
  ∃ k a r, j < k ∧ k ≤ l ∧ AnswerReady w e sig b (UserResources w) i r k a ∧
    SlotModel.FsRun.SysOpen.OpenChan i (traceWith e sig b j).cpu.external a.cpu.external ∧
    Span e sig (Step w e sig i) (j+1) (traceWith e sig b (j+1)) k a ∧
    (∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external a.cpu.external) ∧
    ∀ v, v ≠ i → Frame (SlotModel.Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external a.cpu.external

theorem OpenCut.cut (h : OpenCut w e sig b i j l) : Cut w e sig b i j l := by
  obtain ⟨t,d,r,lo,hi,ready,_,path,fx,held⟩ := h
  exact ⟨t,d,r,lo,hi,ready,path,fx,held⟩

def Route (rr : Addr) : Prop :=
  ∀ {w e sig b j i n ip l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → regRax (traceWith e sig b j).cpu = rr →
    j < l → Stop w e sig b i l → Cut w e sig b i j l

theorem beforeStop {P : Check} {R : Resume.Post}
    (plan : Resume.PlanCost e sig P cost k a R)
    (step : ∀ {t x y o}, P t x y o → Step w e sig i t x y o)
    (atK : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (le : k ≤ l) (stop : Stop w e sig b i l) :
    ∃ t c, k + cost ≤ t ∧ t ≤ l ∧ Span e sig (Step w e sig i) k a t c ∧
      traceWith e sig b t = c ∧ R t c := by
  have early {t c} (path : Span e sig (Step w e sig i) k a t c) : t ≤ l :=
    Nat.le_of_not_lt fun more => stop ((path.traced atK cov).2.2 l le more)
  have mapped := plan.map (Q := Step w e sig i) fun _ _ _ _ _ hit => step hit
  rcases mapped.until (Nat.le_succ_of_le le) with ⟨t,d,path,lo,_,out⟩ | ⟨d,path⟩
  · exact ⟨t,d,lo,early path,path,(path.traced atK cov).2.1,out⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

theorem front (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (route : ∀ {x : View}, SlotModel.SysTransition.Origin (traceWith e sig b) j i ip x →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof cost x (fun u =>
        ∃ y, SlotModel.SysTransition.Fresh i x y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae u)) :
    ∃ c0, Resume.PlanCost e sig (Step w e sig i) (c0+cost) (j+1)
      (traceWith e sig b (j+1)) (fun t h => restricted w h.cpu.external ∧
        ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        SlotModel.SysTransition.AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a t h ∧
        SlotModel.Ready w e h ∧ SlotModel.KernelState h ∧ SlotModel.Kept a h ∧ SlotModel.DataKept a h ∧
        ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view h)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0,(first.history.map (Q := Step w e sig i)
    fun _ _ _ _ _ hit => .pid (.inl hit.1.1)).bind ?_⟩
  rintro k a ⟨raw,_,ent⟩
  have pre := raw.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have path := Registry.PC.Avoid.followOther (sig := sig) (i := k)
    (Widen.input SlotModel.SysTransition.History.protectedInput) (SlotModel.kernelHandler call.env)
    ent.selected.ready ent.selected.kernel
    (SlotModel.FsRun.FamilyFiles.fileLeaf (route ent.origin)) (.refl _)
  refine (path.history.map (Q := Step w e sig i) fun _ _ _ _ _ hit => .leaf hit).weaken ?_
  rintro t h ⟨wide,_,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
  have hist := wide.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => SlotModel.FsRun.FamilyFiles.leafHistory hit
  have ticks := (pre.map (Q := RunGuardCold.Fresh.Tick w e sig b)
    fun _ _ _ _ _ s => Or.inl s).trans (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s))
  have hm := ticks.fold (fun _ z => restricted w z.cpu.external) entry.here.restricted
    fun _ _ _ _ prev _ hit => prev.frame
      ((hit.park entry.here.boot.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  exact ⟨hm,k,a,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩

theorem denied (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (fun t d =>
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
        j+1+cost ≤ t ∧ ∃ k a,
          SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a m r t d))
    (lt : j < l) (stop : Stop w e sig b i l) : OpenCut w e sig b i j l := by
  obtain ⟨t,d,jt,tl,steps,_,path,lo,k,a,out⟩ :=
    beforeStop plan (fun s => .pid (Or.elim s (fun db => .inl db.1.1)
      (fun hit => .inr hit.1.1.1))) rfl entry.here.covered lt stop
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
  have ready : AnswerReady w e sig b (UserResources w) i r t d :=
    RunGuardCold.refusedReady p src call pos
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers out.queued⟩
  have outer : Frame (fun q => OutsideCall i q ∧ Inputs q) (traceWith e sig b j).cpu.external
      d.cpu.external := fun q hq => (out.frame q hq).trans (out.entry.frame q hq.2)
  have fresh : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    outer.mono fun _ hp => ⟨hp.1.2.1,hp.1.1⟩
  have channels : Frame SlotModel.FsRun.SysOpen.ChanBytes (traceWith e sig b j).cpu.external
      d.cpu.external := outer.mono fun q hq =>
    ⟨SlotModel.FsRecovery.SysClose.tables_outside hq.1 i,SlotModel.FsRun.SysOpen.chanInputs q hq⟩
  exact ⟨t,d,r,by omega,tl,ready,.inl channels,steps,FreshKeepW.fx fresh,
    fun _ ne => FreshKeepW.held fresh ne⟩

theorem nonblocking (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip k c)
    (nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (path : Span e sig (Step w e sig i) (j+1) (traceWith e sig b (j+1)) k c)
    (jk : j+1+1 ≤ k) (kl : k ≤ l) (stop : Stop w e sig b i l) : Cut w e sig b i j l := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := RunGuardCold.Fresh.VisitStatPath.answerLeafF call.env entry.here entry.src chk
    call rp jk nb
  obtain ⟨cov,atC,_⟩ := path.traced (b₀ := b) rfl entry.here.covered
  obtain ⟨t,d,lo,tl,tail,_,⟨pick,res,fr⟩,_⟩ :=
    beforeStop ans (fun s => .answer s) atC cov kl stop
  exact ⟨t,d,_,by omega,tl,pick.ready (by decide) res,path.trans tail,FreshKeep.fx fr,
    fun _ ne => FreshKeep.held fr ne⟩

end Kernel.Proofs.Direct.ProcessSwitch.Path
