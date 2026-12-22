import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.RoleLoaderDebugProtected
import Kernel.Proofs.FamilyFilesLeaf
import Kernel.Proofs.SysTransitionReadParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k l n cost : Nat} {i : Fin 16} {ip : Addr}

theorem requestSpan {T : Check} {nr : Nat}
    (cov : CoveredPrefix e sig b k) (actual : traceWith e sig b k = a)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k nr)
    (path : Span e sig T k a l c)
    (keep : ∀ {t u v o}, T t u v o →
      Frame SysTransition.GuardBytes u.cpu.external v.cpu.external ∧
      v.cpu.CR3 = u.cpu.CR3 ∧ v.cpu.CPL = 0) :
    Transport.request FsRun.lm pin (traceWith e sig b) j l nr := by
  have out := path.fold (fun t z => CoveredPrefix e sig b t ∧ traceWith e sig b t = z ∧
      Transport.request FsRun.lm pin (traceWith e sig b) j t nr)
    ⟨cov,actual,req⟩ (by
      rintro t u v o ⟨cv,atU,live⟩ edge hit
      obtain ⟨next,atV,_⟩ := edge.actual atU cv
      subst u v
      obtain ⟨fr,root,priv⟩ := keep hit
      exact ⟨next,rfl,SysTransition.request_next live fr root priv⟩)
  exact out.2.2

theorem dispatchRequest (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c)
    (zero : i = 0) :
    Transport.request FsRun.lm pin (traceWith e sig b) j l
      (regRax (traceWith e sig b j).cpu).toNat := by
  subst i
  have o := ent.origin
  have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
  exact requestSpan ent.covered ent.state (ent.request svc) hist fun hit =>
    ⟨hit.1.frame.mono fun _ hp => .inl (.inl hp),hit.1.kernel.root,hit.1.kernel.priv.2⟩

theorem entryPlan (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (route : ∀ {x : View}, SysTransition.Origin (traceWith e sig b) j i ip x →
      SysTransition.Driver.Framed.Safe.Proof cost x (fun u => ∃ y, SysTransition.Fresh i x y ∧
        SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae u)) :
    ∃ c0, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (c0+cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c =>
        (i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l
          (regRax (traceWith e sig b j).cpu).toNat) ∧ restricted w c.cpu.external ∧
        ∃ k a, Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        SysTransition.AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c ∧ k + cost ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        ∃ x y, SysTransition.Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have hb := entry.here.boot
  refine ⟨c0,ordinaryCallPlan (T := OrdinaryCall w e sig) entry
    (fun act db ent pr => NetRun.debugDeliveryProtected hb act db ent pr) ?_ fun s => s⟩
  refine (first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (.inl hit)).bind ?_
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := SysTransition.PidStep w e sig)
    fun _ _ _ _ _ hit => Or.inl hit.1.1
  have path := Registry.PC.Avoid.followOther (sig := sig) (i := k)
    (Widen.input SysTransition.History.protectedInput) (kernelHandler call.env)
    ent.selected.ready ent.selected.kernel
    (SlotModel.FsRun.FamilyFiles.fileLeaf (route ent.origin)) (.refl _)
  refine (path.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inr (Kernel.Proofs.Direct.NetRun.DenialVisit.RowLeaf.fixed (P := HistKept) hit)).weaken ?_
  rintro l c ⟨wide,lo,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
  have hist := wide.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => Leaf.original hit
  have trace := (pre.map (Q := Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
    (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s))
  have hm := trace.fold (fun _ z => restricted w z.cpu.external) entry.here.restricted
    fun _ _ _ _ prev _ hit => prev.frame ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  exact ⟨dispatchRequest ent hist,hm,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked Safe.test_near
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked Safe.routeRead
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked Safe.tail2084da
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked Safe.routeWrite
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked Safe.tail2082d4

slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Framed Safe.test_near
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Framed Safe.routeRead
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Framed Safe.tail2084da
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Framed Safe.routeWrite
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.Framed Safe.tail2082d4

open Direct.LoaderBoundary (AvoidCert)
variable {s : TraceStates} {x : View}

theorem routedRead (o : SysTransition.Origin s j i ip x) (nr : regRax (s j).cpu = 0) :
    SysTransition.Driver.Framed.Safe.Proof 183 x (fun u =>
      ∃ y, SysTransition.Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x2084da (SysTransition.number y) 10 :=
    num.symm ▸ Framed.Safe.routeRead
  apply AvoidCert.bind (k := 2)
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (Framed.Safe.tail2084da h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact SysTransition.popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change SysTransition.number y = 19 at mm
    exact False.elim ((show (0 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
