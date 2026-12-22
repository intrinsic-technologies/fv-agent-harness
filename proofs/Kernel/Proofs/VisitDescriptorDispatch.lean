import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.SysCallDescDispatch
import Kernel.Proofs.SysCallFcntlQuietPlan
import Kernel.Proofs.ProcessRunDriverReplay

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked Safe.routePipe2
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked Safe.routeDup2
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked Safe.routeFcntl
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked Safe.tail20833a
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked Safe.tail208458
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked Safe.tail2083e2
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Framed Safe.routePipe2
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Framed Safe.routeDup2
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Framed Safe.routeFcntl
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Framed Safe.tail20833a
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Framed Safe.tail208458
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Checked
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Framed Safe.tail2083e2

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep AtDispatchEntry
  IssuedCall PidStep)
open SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem descTail {nr dst land : Addr} {x y z : View}
    (tail : SysTransition.Driver.Framed.Safe.TailCall dst land)
    (f : Fresh i x y) (h : SysTransition.Selected dst y z) (num : number y = nr)
    (atLand : land = SysTransition.handler nr.toNat) (n19 : nr ≠ 19) :
    SysTransition.Driver.Framed.Safe.Proof 2 z (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y nr.toNat 0x200cae u) := by
  apply (tail h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [pc,atLand]
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact (n19 (num.symm.trans mm)).elim
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

def DescNr (v : Addr) : Prop := v = 27 ∨ v = 28 ∨ v = 29

theorem routedDesc {s : TraceStates} {x : View} (o : Origin s j i ip x)
    (nr : DescNr (regRax (s j).cpu)) :
    SysTransition.Driver.Framed.Safe.Proof 183 x (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1
  rcases nr with nr | nr | nr
  · have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20833a (number y) 10 :=
      (num.trans nr).symm ▸ Framed.Safe.routePipe2
    apply AvoidCert.bind (k := 2)
      (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num,nr]; decide) route)
    intro z h
    rw [nr]
    exact descTail Framed.Safe.tail20833a f h (num.trans nr) (by decide) (by decide)
  · have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x208458 (number y) 10 :=
      (num.trans nr).symm ▸ Framed.Safe.routeDup2
    apply AvoidCert.bind (k := 2)
      (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num,nr]; decide) route)
    intro z h
    rw [nr]
    exact descTail Framed.Safe.tail208458 f h (num.trans nr) (by decide) (by decide)
  · have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x2083e2 (number y) 10 :=
      (num.trans nr).symm ▸ Framed.Safe.routeFcntl
    apply AvoidCert.bind (k := 2)
      (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num,nr]; decide) route)
    intro z h
    rw [nr]
    exact descTail Framed.Safe.tail2083e2 f h (num.trans nr) (by decide) (by decide)

def AtHandler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) (c0 : Nat) : Resume.Post := fun l c =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    j+1+c0 ≤ k ∧ AtDispatchEntry w e sig b j i ip k a ∧
    Span e sig (SysTransition.History.Step w e sig) k a l c ∧ k+183 ≤ l ∧
    SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    ∃ x, (∃ y, Fresh i (view a) y ∧
      SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x) ∧
      Matches x (view c)

theorem descPrefix (call : IssuedCall w e sig b j i n ip)
    (nr : DescNr (regRax (traceWith e sig b j).cpu)) :
    ∃ c0, (c0 = 0 ∨ c0 = 13) ∧ Resume.PlanCost e sig (Prefix w e sig) (c0+183) (j+1)
      (traceWith e sig b (j+1)) (AtHandler w e sig b j i ip c0) := by
  have he := call.env
  obtain ⟨c0,h0,first⟩ := call.entryDriverChecked
  refine ⟨c0,h0,(first.history.map (Q := Prefix w e sig)
      fun _ _ _ _ _ hit => Or.inl hit).bind ?_⟩
  rintro k a ⟨pre0,lo0,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he ent.selected
    (routedDesc ent.origin nr) (.refl _)).history.map (Q := Prefix w e sig)
    fun _ _ _ _ _ t => Or.inr t).weaken
  rintro l c ⟨hist,lo,sel,kp,dk,x,run,mt⟩
  exact ⟨k,a,pre,lo0,ent,SysTransition.Driver.Framed.Step.path hist,lo,sel,kp,dk,x,run,mt⟩

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor
