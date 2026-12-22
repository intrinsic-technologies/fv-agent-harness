import Kernel.Proofs.AssemblySliceFaultOwner
import Kernel.Proofs.UserFaultCheckedLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick Costed)
open SlotModel.Schedule (owner scan_owner ScanReturn RetryAt ScanWords scanBP scanTop stateWord
  LoadSite OutsideScan)
open SlotModel.SysTransition (slotNum ControlStep RestoreRoot)
open SlotModel.FaultDispatch (Resources checkedLoadUnowned CleanupStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c : PlatformState} {k m t : Nat} {i v : Fin 16} {o : StepObs}

structure FaultLoad (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (i v : Fin 16)
    (m l : Nat) (a : PlatformState) : Prop where
  first : FirstSurvivor x i v
  history : ∃ t c, FaultDecision w e sig b k x y i m t c ∧
    ScanReturn false 0x20749b (slotNum v) (view c) ∧
    Span e sig (ControlStep Registry.PC.Journal.kept w e sig) t c l a ∧ t + 13 ≤ l ∧
    SlotModel.Kept c a ∧ SlotModel.DataKept c a ∧ SlotModel.Trap.Caches c a ∧
    Frame OutsideScan c.cpu.external a.cpu.external
  checked : Span e sig (CheckedTick w e sig b) (k+1) y l a
  elapsed : k+1+(m+13) ≤ l
  ctx : SlotModel.FaultDispatch.Context w e a
  site : LoadSite v a
  outer : memLoad a.cpu.external 0x123ff48 64 = 0x20749b
  run : stateWord a.cpu.external v = 1
  empty : owner a.cpu.external = 0xffffffff
  cr3 : a.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot a.cpu.external none
  registered : RunService.Registration e sig b l a
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = a
  edges : Span e sig (RunEdge w e sig) 0 b l a
  available : restricted w a.cpu.external

theorem FaultDecision.load (h : FaultDecision w e sig b k x y i m t c)
    (hb : Booted pin w e b) (src : LaterUser w e sig b k x i)
    (first : FirstSurvivor x i v) (run : stateWord c.cpu.external v = 1)
    (ret : ScanReturn false 0x20749b (slotNum v) (view c)) :
    Resume.PlanCost e sig (CheckedTick w e sig b) 13 t c (FaultLoad w e sig b k x y i v m) := by
  have empty := h.unowned src
  have plan := checkedLoadUnowned (base := b) (k := t) (sig := sig) hb.2.1 hb.1 h.ctx ret empty
  apply plan.history.weaken
  rintro l a ⟨ticks,_,path,len,ctx,kept,data,cache,fr,site,outer⟩
  obtain ⟨cov,atA,_⟩ := ticks.traced h.actual h.covered
  have reg := CleanupStep.registration (path.map fun _ _ _ _ _ hit => CleanupStep.trap hit.1.1)
    h.registered hb
  have edges := h.edges.trans (ticks.map (Q := RunEdge w e sig) fun _ _ _ _ _ step => step.1.step)
  refine ⟨first,⟨t,c,h,ret,path,len,kept,data,cache,fr⟩,h.checked.trans ticks,?_,ctx,site,outer,
    (stateWord.outside fr v).trans run,(fr.load (n := 32) scan_owner).trans empty,
    kept.root.trans h.cr3,h.root.scan fr,reg,cov,atA,edges,?_⟩
  · have := h.length
    omega
  · exact edges.fold (fun _ a => restricted w a.cpu.external) (boot_restricted hb)
      (fun _ _ _ _ prev _ hit => prev.frame (hit.frame.mono fun _ hp => .inr (.inr hp)))

end Kernel.Proofs.Direct.RunGuardCold
