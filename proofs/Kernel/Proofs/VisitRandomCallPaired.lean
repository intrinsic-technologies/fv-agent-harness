import Kernel.Proofs.VisitRandomCallEntry
import Kernel.Proofs.AssemblyPipeEffects
import Kernel.Proofs.VisitRandomCallTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck WithRx TameKcS TameKcR ParkKeep costCarry)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.RandomRun (UserWrite)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {i : Fin 16} {k l : Nat} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem widen_phys {p : Addr} (h : Widen ParkKeep p) : StackCopy.PhysKeep p := by
  rcases h with park | guard | pid | clock | budget | admin
  · exact .inl (.inl (.inl park))
  · exact .inr (.inl guard)
  · exact .inr (.inr (.inl pid))
  · exact .inl (.inr clock)
  · exact .inr (.inr (.inr (.inl budget)))
  · exact .inr (.inr (.inr (.inr admin)))

omit [Kernel.Proofs.NetworkConfig] in
theorem userWrite_dma (p : Addr) (v : UInt8) (hp : UserWrite i p v) : ¬ Direct.HighCert.Dma p := by
  have b := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds i).1
  unfold UserWrite PhysRange.contains at hp
  have c := hp.1
  intro d
  have := d.2
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem userWrite_nic (hw : valid w) (p : Addr) (v : UInt8) (hp : UserWrite i p v) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have b := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds i).1
  unfold UserWrite PhysRange.contains at hp
  have c := hp.1
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem RandomTick.widen (h : RandomTick i w e sig k a c o)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i) :
    CodeCheck (fun _ => False) (UserWrite i) w e sig (TameKcR True (Widen ParkKeep) e sig) k a c o := by
  have d := SysTransition.CodeCheck.dropRx (SysTransition.CodeCheck.dropSlot h)
  refine ⟨⟨d.1.1,⟨fun q v mem hq => d.1.2.1.1 q v mem (widen_phys hq),d.1.2.1.2⟩,fun _ => ?_⟩,d.2⟩
  by_cases hs : i = 0
  · intro v act ne
    exfalso
    apply ne
    have zero : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) a).cpu.CR3 = some 0 := by
      rw [(raised_fields (sig k) a).2.2.2.2.2.2.2.1,root,hs]
      exact Direct.Schedule.active_slot 0
    exact Option.some.inj (act.symm.trans zero)
  · exact d.1.2.2 hs

def RootTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t x y o => RandomTick i w e sig t x y o ∧ x.cpu.CR3 = c6iMetalLayout.slotPml4 i

theorem bodyPaired (hw : valid w) (he : EnvValid c6iMetalLayout e) (base : PlatformState)
    (inp : EntryInputs w e i c) (root : c.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hm : restricted w c.cpu.external) :
    ∃ n, Resume.PlanCost e sig (fun t x y o => RootTick i w e sig t x y o ∧
      StrongParkTick w e sig base t x y o) n l c (fun l' d =>
        (Span e sig (RootTick i w e sig) l c l' d ∧ l+n ≤ l' ∧
          ((HighCert.TrapResult (fun _ => False) w e c (Direct.RandomRun.Answer i (view c)) d ∧
            Direct.SysTransition.kernelCode d.cpu.CS) ∧ d.cpu.CR3 = c6iMetalLayout.slotPml4 i)) ∧ restricted w d.cpu.external) := by
  have pathOf : ∀ {n}, Resume.PlanCost e sig (RandomTick i w e sig) n l c
      (fun _ d => HighCert.TrapResult (fun _ => False) w e c (Direct.RandomRun.Answer i (view c)) d ∧
        Direct.SysTransition.kernelCode d.cpu.CS) →
      Resume.PlanCost e sig (fun t x y o => RootTick i w e sig t x y o ∧
        StrongParkTick w e sig base t x y o) n l c (fun l' d =>
        (Span e sig (RootTick i w e sig) l c l' d ∧ l+n ≤ l' ∧
          ((HighCert.TrapResult (fun _ => False) w e c (Direct.RandomRun.Answer i (view c)) d ∧
            Direct.SysTransition.kernelCode d.cpu.CS) ∧ d.cpu.CR3 = c6iMetalLayout.slotPml4 i)) ∧ restricted w d.cpu.external) := by
    intro n path
    have carried := costCarry (X := fun _ x _ _ => x.cpu.CR3 = c6iMetalLayout.slotPml4 i)
      (H := fun _ x => x.cpu.CR3 = c6iMetalLayout.slotPml4 i) path root
      (fun _ chk cur => ⟨cur,(SysTransition.CodeCheck.control chk).1.kept.root.trans cur⟩)
    exact SysTransition.PipeEffects.pairedPlan (T := RootTick i w e sig) base carried
      (fun hit => hit.1.widen hit.2) hm hw userWrite_dma (userWrite_nic hw)
  by_cases ok : Direct.RandomRun.permission (view c).ram i (view c).regs[6] (view c).regs[2] = 0
  · obtain ⟨n,run⟩ := grantedTrap (sig := sig) hw he ok
    exact ⟨n,pathOf (run (j := l) inp.args inp.present inp.tree inp.backed inp.ready inp.segments
      (.refl _) (.refl _) inp.cs)⟩
  · obtain ⟨n,run⟩ := deniedTrap (sig := sig) hw he ok
    exact ⟨n,pathOf (run (j := l) inp.args inp.ready inp.segments (.refl _) (.refl _) inp.cs)⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
