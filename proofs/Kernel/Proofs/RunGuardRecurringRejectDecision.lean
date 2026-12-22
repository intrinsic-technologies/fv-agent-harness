import Kernel.Proofs.RunGuardRecurringRejectScan
import Kernel.Proofs.AssemblySliceFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open Schedule (Logged)
open SlotModel (KernelChecked ControlledKernel)
open SlotModel.Schedule (ScanFrame ScanReturn Tried roundSlot roundCost stateWord skipWord
  RetryAt scanBP scanTop ScanWords)
open SlotModel.SysTransition (RestoreRoot slotNum)
open SlotModel.FaultDispatch (ScanDecision)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z c : PlatformState} {k t l cost total : Nat} {i : Fin 16} {ret : Addr}

structure RejectedDecision (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState)
    (cost t : Nat) (z : PlatformState) (total l : Nat) (c : PlatformState) : Prop where
  pick : RejectedPick w e sig b i ret k x cost t z
  history : ∃ j y tail, Span e sig (Logged e sig (KernelChecked w e sig)) t z j y ∧
    t + (20 + roundCost 0 z.cpu.external 16 0) ≤ j ∧
    ScanFrame w e sig j z y ∧ Tried false 0 0 0x2071d0 (view y) ∧
    Span e sig (Logged e sig (KernelChecked w e sig)) j y l c ∧
    j + tail ≤ l ∧ Frame Inputs y.cpu.external c.cpu.external ∧
    total = 20 + roundCost 0 z.cpu.external 16 0 + tail ∧ ScanDecision false 0 0 0x2071d0 tail c
  checked : Span e sig (CheckedTick w e sig b) t z l c
  elapsed : t+total ≤ l
  frame : ScanFrame w e sig l z c
  cr3 : c.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot c.cpu.external none
  image : UserState.Image c.cpu.external
  memory : UserRun.UserMemory c.cpu.external
  live : ∀ v, Transport.live ProcessRun.lm c v ↔ v ≠ i ∧ Transport.live ProcessRun.lm x v
  registered : RunService.Registration e sig b l c
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = c

theorem RejectedDecision.choice
    (h : RejectedDecision w e sig b i ret k x cost t z total l c) :
    (ScanReturn false 0x2071d0 0xffffffff (view c) ∧ ∀ v, skipWord c.cpu.external v) ∨
    ∃ v, FirstSurvivor x i v ∧
      ((stateWord c.cpu.external v = 2 ∧ RetryAt 0 v.val (scanBP false) (view c) ∧
        c.cpu.GPR[4] = scanTop false ∧ ScanWords false 0 0x2071d0 c.cpu.external) ∨
       (stateWord c.cpu.external v = 1 ∧ ScanReturn false 0x2071d0 (slotNum v) (view c))) := by
  have index (v : Fin 16) : roundSlot 0 v.val = v := by
    apply Fin.ext
    exact (congrArg (fun a => a % 16) (Nat.zero_add v.val)).trans (Nat.mod_eq_of_lt v.isLt)
  have active (v : Fin 16) : (stateWord c.cpu.external v = 1 ∨ stateWord c.cpu.external v = 2) ↔
      v ≠ i ∧ Transport.live ProcessRun.lm x v :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _) v).symm.trans (h.live v)
  have before {d : Nat} (skip : ∀ a, 0 ≤ a → a < d → skipWord c.cpu.external (roundSlot 0 a))
      (u : Fin 16) (lt : u.val < d) : skipWord c.cpu.external u := by
    have miss := skip u.val (Nat.zero_le _) lt
    rwa [index] at miss
  have least {v : Fin 16} (skip : ∀ u : Fin 16, u.val < v.val → skipWord c.cpu.external u)
      (hit : stateWord c.cpu.external v = 1 ∨ stateWord c.cpu.external v = 2) :
      FirstSurvivor x i v := by
    obtain ⟨ne,old⟩ := (active v).mp hit
    refine ⟨ne,old,?_⟩
    intro u lt other live
    exact ((active u).mpr ⟨other,live⟩).elim (skip u lt).2 (skip u lt).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stop⟩ := h.history
  rcases stop with ⟨_,d,_,lt,skip,wait,retry,sp,stack⟩ | ⟨_,skip,out⟩ | ⟨_,d,v,run,out⟩
  · let v : Fin 16 := ⟨d,lt⟩
    have eq : roundSlot 0 d = v := index v
    rw [eq] at wait
    exact .inr ⟨v,least (before skip) (.inr wait),.inl ⟨wait,retry,sp,stack⟩⟩
  · exact .inl ⟨out,fun v => before skip v v.isLt⟩
  · have eq : v.val = d := by
      rw [← run.slot]
      exact (congrArg (fun a => a % 16) (Nat.zero_add d)).trans (Nat.mod_eq_of_lt run.lt)
    exact .inr ⟨v,least (fun u lt => before run.skip u (by rw [← eq]; exact lt)) (.inl run.run),
      .inr ⟨run.run,out⟩⟩

end Kernel.Proofs.Direct.RunGuardCold
