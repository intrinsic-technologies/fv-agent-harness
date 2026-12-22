import Kernel.Proofs.NicAdminGetcwdRootBody
import Kernel.Proofs.FsSyscallPipe2Seg
import Kernel.Proofs.SysTransitionReadTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {j n : Nat} {a : PlatformState} {i : Fin 16} {Q : View → Prop}

theorem pipe2TrackPlan (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a)
    (track : HighCert.ATrackTP w C ParkKeep (fun _ => False) (UserCopy.Bulk.slotStores true i) n
      (view a) Q)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    Resume.PlanCost e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (TameKcR C ParkKeep e sig)) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a Q c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  have code := ATrackTP.trapCodeR (e := e) (sig := sig) track
  refine (followCodeK (I := fun _ _ => True) (i := j) code (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
    Direct.HighCert.Policy.none trivial (fun p => TameKcR.pause p fun _ hp => hp.nmi) kc).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l : Nat} {i : Fin 16} {Q : View → Prop}

theorem pipe2TrackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (track : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackTP w C
      SlotModel.SysTransition.ParkKeep (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i)
      n (view h) Q) :
    Resume.PlanCost e sig (Tick w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  by_cases zero : i = 0
  · have planb := SlotModel.SysTransition.pipe2TrackPlan (C := False) (sig := sig) (j := l)
      he ready (.inl kc.segments) (track fun f => f.elim) kc.cs
    have paired := SlotModel.SysTransition.codeTicksPaired b
      (planb.map fun _ _ _ _ _ hit => SlotModel.SysTransition.CodeCheck.dropReads hit) hm (root zero) hw
      SlotModel.SysTransition.slotStores_dma (SlotModel.SysTransition.slotStores_nic hw)
    refine ((paired.map (Q := Tick w e sig b) fun _ _ _ _ _ hit =>
      .inr (.inr ⟨SlotModel.SysTransition.ParkRich.tick hit.1,hit.2⟩)).history).weaken ?_
    rintro l2 c2 ⟨body,_,⟨⟨pathB,_,res2,kc2⟩,_⟩⟩
    exact SegEnd.ofTrap kc body
      (pathB.map fun _ _ _ _ _ hit => (SlotModel.SysTransition.CodeCheck.control hit).1)
      (RunGuardCold.mxcsrSpan pathB fun hit => (SlotModel.SysTransition.CodeCheck.check hit).2)
      res2 kc2
  · have planb := SlotModel.SysTransition.pipe2TrackPlan (C := True) (sig := sig) (j := l)
      he ready (.inl kc.segments) (track fun _ => zero) kc.cs
    have paired := SlotModel.SysTransition.codeTicksAtPaired b planb hm hw
      SlotModel.SysTransition.slotStores_dma (SlotModel.SysTransition.slotStores_nic hw)
    refine ((paired.map (Q := Tick w e sig b) fun _ _ _ _ _ hit =>
      .inr (.inr ⟨SlotModel.SysTransition.ParkRich.tick hit.1,hit.2⟩)).history).weaken ?_
    rintro l2 c2 ⟨body,_,⟨⟨pathB,_,res2,kc2⟩,_⟩⟩
    exact SegEnd.ofTrap kc body
      (pathB.map fun _ _ _ _ _ hit => (SlotModel.SysTransition.CodeCheck.control hit).1)
      (RunGuardCold.mxcsrSpan pathB fun hit => (SlotModel.SysTransition.CodeCheck.check hit).1.2)
      res2 kc2

theorem pipe2StackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCert n (view h) Q) :
    Resume.PlanCost e sig (Tick w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) :=
  pipe2TrackSeg (i := i) he hw ready kc hm root fun _ =>
    SlotModel.HighCert.ATrackTP.ofStack cert SlotModel.SysTransition.park_kstack

end Kernel.Proofs.Direct.RunGuardCold.Fresh
