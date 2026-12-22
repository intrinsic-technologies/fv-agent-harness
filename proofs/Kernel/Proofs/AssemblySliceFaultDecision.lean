import Kernel.Proofs.AssemblySliceFaultRound
import Kernel.Proofs.AssemblySliceFaultExits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick)
open Kernel.Proofs.Direct.SlotModel.Schedule (ScanReturn RetryAt ScanWords roundSlot stateWord
  scanTop scanBP skipWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep RestoreRoot slotNum)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (Resources ScanExit CleanupStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c : PlatformState} {k cost t : Nat} {i : Fin 16} {o : StepObs}

structure FaultDecision (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (i : Fin 16)
    (total l : Nat) (c : PlatformState) : Prop where
  history : ∃ amount j a tail, FaultRound w e sig b k x y i amount j a ∧
    total = amount + tail ∧ Span e sig (ControlStep Registry.PC.Journal.kept w e sig) j a l c ∧
    j + tail ≤ l ∧ ScanExit w e false 0 0 0x20749b none a tail c
  checked : Span e sig (CheckedTick w e sig b) (k+1) y l c
  length : k+1+total ≤ l
  ctx : SlotModel.FaultDispatch.Context w e c
  cr3 : c.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot c.cpu.external none
  live : ∀ v, Transport.live ProcessRun.lm c v ↔ v ≠ i ∧ Transport.live ProcessRun.lm x v
  registered : RunService.Registration e sig b l c
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = c
  edges : Span e sig (RunEdge w e sig) 0 b l c

def FirstSurvivor (x : PlatformState) (i v : Fin 16) : Prop :=
  v ≠ i ∧ Transport.live ProcessRun.lm x v ∧
    ∀ u : Fin 16, u.val < v.val → u ≠ i → ¬ Transport.live ProcessRun.lm x u

theorem FaultDecision.choice (h : FaultDecision w e sig b k x y i cost t c) :
    (ScanReturn false 0x20749b 0xffffffff (view c) ∧
      ∀ u, u ≠ i → ¬ Transport.live ProcessRun.lm x u) ∨
    ∃ v, FirstSurvivor x i v ∧
      ((stateWord c.cpu.external v = 2 ∧ RetryAt 0 v.val (scanBP false) (view c) ∧
        c.cpu.GPR[4] = scanTop false ∧ ScanWords false 0 0x20749b c.cpu.external) ∨
       (stateWord c.cpu.external v = 1 ∧ ScanReturn false 0x20749b (slotNum v) (view c))) := by
  have zero (v : Fin 16) : roundSlot 0 v.val = v := by
    apply Fin.ext
    exact (congrArg (fun m => m % 16) (Nat.zero_add v.val)).trans (Nat.mod_eq_of_lt v.isLt)
  have alive (v : Fin 16) : (stateWord c.cpu.external v = 1 ∨ stateWord c.cpu.external v = 2) ↔
      v ≠ i ∧ Transport.live ProcessRun.lm x v :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _) v).symm.trans (h.live v)
  have skipped {d : Nat} (skip : ∀ j, 0 ≤ j → j < d → skipWord c.cpu.external (roundSlot 0 j))
      (u : Fin 16) (lt : u.val < d) (ne : u ≠ i) (live : Transport.live ProcessRun.lm x u) : False := by
    have miss := skip u.val (Nat.zero_le _) lt
    rw [zero] at miss
    exact ((alive u).mpr ⟨ne,live⟩).elim miss.2 miss.1
  obtain ⟨_,_,_,_,_,_,_,_,exit⟩ := h.history
  rcases exit.decision with ⟨_,d,_,lt,skip,blocked,retry,sp,stack⟩ | ⟨_,skip,out⟩ | ⟨_,d,v,run,out⟩
  · let v : Fin 16 := ⟨d,lt⟩
    have eq : roundSlot 0 d = v := zero v
    rw [eq] at blocked
    obtain ⟨ne,live⟩ := (alive v).mp (.inr blocked)
    exact .inr ⟨v,⟨ne,live,skipped skip⟩,.inl ⟨blocked,retry,sp,stack⟩⟩
  · exact .inl ⟨out,fun u => skipped skip u u.isLt⟩
  · have index : v.val = d := by
      rw [← run.slot]
      exact (congrArg (fun m => m % 16) (Nat.zero_add d)).trans (Nat.mod_eq_of_lt run.lt)
    obtain ⟨ne,live⟩ := (alive v).mp (.inl run.run)
    exact .inr ⟨v,⟨ne,live,fun u lt => skipped run.skip u (by rw [← index]; exact lt)⟩,
      .inr ⟨run.run,out⟩⟩

end Kernel.Proofs.Direct.RunGuardCold
