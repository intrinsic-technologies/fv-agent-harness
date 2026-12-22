import Kernel.Proofs.SysTransitionTameReads
import Kernel.Proofs.HighCopyIngressAfterReload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n k : Nat} {b a c base : PlatformState} {o : StepObs} {C : Prop}
  {J : Addr → UInt8 → Prop} {Kc : Check} {R : Resume.Post}

theorem trap_paired (h : HighCert.TrapSecure (fun _ => False) J w e sig k a c o) :
    RunIngress.PairedAll w e sig base k a c o :=
  .inr (.inr (.inl ⟨_,_,h,fun _ _ hd _ => hd.elim⟩))

theorem CodeCheck.paired (h : CodeCheck (fun _ => False) J w e sig Kc k a c o) :
    RunIngress.PairedAll w e sig base k a c o :=
  trap_paired h.1.1.1

def ParkPaired (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) : Check := fun k a c o =>
  ParkRich w e sig base k a c o ∧ RunIngress.PairedAll w e sig base k a c o

theorem codeTicksPaired (base : PlatformState)
    (path : Resume.PlanCost e sig
      (CodeCheck (fun _ => False) J w e sig (TameKc ParkKeep e sig)) n k b R)
    (hm : restricted w b.cpu.external)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some v → v = 0)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (ParkPaired w e sig base) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (TameKc ParkKeep e sig)) k b l c ∧
        k + n ≤ l ∧ R l c) ∧ restricted w c.cpu.external ∧ c.cpu.CR3 = b.cpu.CR3) := by
  have carried := costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ a.cpu.CR3 = b.cpu.CR3)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = b.cpu.CR3) path.history ⟨hm,rfl⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.kept.root.trans cur.2⟩)
  exact carried.map fun t a _ _ _ hit =>
    ⟨⟨⟨⟨hit.1.1.1.1.priv.1,hit.1.1.1.2,hit.1.1.1.1.run,hit.2.1,.inl hit.1.1.1.1.live.uart⟩,
      trap_guard_at hit.1.1.1.1 (reads_service fun v act => root v (by
        rw [(Kept.raise a (sig t)).root,hit.2.2] at act
        exact act))⟩,
      park_step hit.1.1.1.1 hw hit.1.1.2.1 hit.1.2 hit.1.1.2.2 dma nic⟩,
      CodeCheck.paired hit.1⟩

theorem codeTicksAtPaired (base : PlatformState)
    (path : Resume.PlanCost e sig
      (CodeCheck (fun _ => False) J w e sig (TameKcR True ParkKeep e sig)) n k b R)
    (hm : restricted w b.cpu.external) (hw : valid w)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (ParkPaired w e sig base) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (TameKcR True ParkKeep e sig)) k b l c ∧
        k + n ≤ l ∧ R l c) ∧ restricted w c.cpu.external) := by
  have carried := costCarry (X := fun t a _ _ => BootPair.ModelReplay w e sig t a)
    (H := fun _ y => restricted w y.cpu.external) path.history hm
    (fun _ chk cur => ⟨chk.1.1.1.modelReplay cur,chk.1.1.1.retain cur⟩)
  exact carried.map fun _ _ _ _ _ hit =>
    ⟨⟨⟨⟨hit.1.1.1.1.priv.1,hit.1.1.1.2,hit.1.1.1.1.run,hit.2,.inl hit.1.1.1.1.live.uart⟩,
      trap_guard_at hit.1.1.1.1 (hit.1.1.2.2 trivial)⟩,
      park_step hit.1.1.1.1 hw hit.1.1.2.1.1 hit.1.2 hit.1.1.2.1.2 dma nic⟩,
      CodeCheck.paired hit.1⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
