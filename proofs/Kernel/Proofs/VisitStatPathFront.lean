import Kernel.Proofs.VisitStatPathTick
import Kernel.Proofs.AssemblyVisitRoute
import Kernel.Proofs.ProcessRunDriverReplay

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.routeStat
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.routeLstat
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.tail20843e
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.routeStat
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.routeLstat
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.tail20843e

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen OrdinaryCall)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept Replied finishAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep IssuedCall
  AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.ProcessRun (field lm)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {s : TraceStates} {b : PlatformState} {j n : Nat} {i : Fin 16} {ip r : Addr} {x : View}
    {len : Nat}

theorem routedStat (o : Origin s j i ip x) (nr : regRax (s j).cpu = r)
    (low : r.toNat < 36) (ordinary : r ≠ 19)
    (route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r len)
    (land : SysTransition.handler r.toNat = 0x204250) :
    SysTransition.Driver.Framed.Safe.Proof (162 + ((9 + len) + 2)) x (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := (9 + len) + 2)
    (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route' : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e (number y) len :=
    num.symm ▸ route
  apply AvoidCert.bind (k := 2)
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; omega) route')
  intro z h
  apply (Framed.Safe.tail20843e h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr,land]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim (ordinary (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

theorem frontPlanOf {cost : Nat} (call : IssuedCall w e sig b j i n ip)
    (routed : ∀ {x : View}, Origin (traceWith e sig b) j i ip x →
      SysTransition.Driver.Framed.Safe.Proof cost x (fun u => ∃ y, Fresh i x y ∧
        SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae u)) :
    ∃ c0, Resume.PlanCost e sig (OrdinaryCall w e sig) (c0 + cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) k a l c ∧
        k + cost ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
        SlotModel.DataKept a c ∧ ∃ x y, Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) := by
  have he := call.env
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0,(first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind ?_⟩
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((Registry.PC.Avoid.followOther (i := k) (sig := sig)
      (Widen.input SysTransition.History.protectedInput) (kernelHandler he)
      ent.selected.ready ent.selected.kernel
      (fileLeaf (routed ent.origin)) (.refl _)).history.map
      (Q := OrdinaryCall w e sig) fun _ _ _ _ _ s => .inr (Kernel.Proofs.Direct.NetRun.DenialVisit.RowLeaf.fixed (P := HistKept) s)).weaken
  rintro l c ⟨span,lo,rd,kc,kp,dk,_,u,⟨y,fresh,hd⟩,mt⟩
  exact ⟨k,a,pre,ent,span,lo,rd,kc,kp,dk,u,y,fresh,hd,mt⟩

theorem frontPlan (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = r) (low : r.toNat < 36) (ordinary : r ≠ 19)
    (route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r len)
    (land : SysTransition.handler r.toNat = 0x204250) :
    ∃ c0, Resume.PlanCost e sig (OrdinaryCall w e sig) (c0 + (162 + ((9 + len) + 2))) (j+1)
      (traceWith e sig b (j+1)) (fun l c => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) k a l c ∧
        k + (162 + ((9 + len) + 2)) ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
        SlotModel.DataKept a c ∧ ∃ x y, Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) :=
  frontPlanOf call fun o => routedStat o nr low ordinary route land

def StatVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (b : PlatformState) : Check :=
  fun t x y o => OrdinaryCall w e sig t x y o ∨ VStatTick w e sig i b t x y o

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
