import Kernel.Proofs.NicAdminMacTrackSlot
import Kernel.Proofs.NicAdminMacTrapRxCheck
import Kernel.Proofs.NicAdminMacSlotReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def MemProtected (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (a : PlatformState) : Prop :=
  ∀ model, Booted pin w e model → traceWith e sig model k = a →
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a)

def SlotEdge (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => C → MemProtected w e sig k a ∨
    (∃ x pc op, HighCert.TrapWitness D J w e sig k a c o x pc op ∧ SlotModel.Site pc op) ∨
    Trap.Interruption w e sig k a c o

def TameKcS (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => TameKcR C K e sig k a c o ∧ SlotEdge C D J w e sig k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n k : Nat} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {x : View}
  {a c : PlatformState} {o : StepObs}

theorem TameKcS.pause (p : Trap.Interruption w e sig k a c o)
    (nmi : ∀ p, K p → ¬ NmiFrameBytes awsInterruptProfile p) : TameKcS C K D J w e sig k a c o :=
  ⟨TameKcR.pause p nmi,fun _ => .inr (.inr p)⟩

theorem ATrackS.trapCodeS (h : HighCert.ATrackS w C K D J n x Q) :
    TrapCodeX D J w e sig (TameKcS C K D J w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    refine .step o ((Direct.HighCert.Public.direct site.stable).atView o.stable) t.1.1 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.2⟩,fun _ => trap_readsDirect step site⟩,
        fun _ => .inr (.inl ⟨z,pc,op,step,site⟩)⟩)
      ip g fun sample _ => ih sample
  | @memory n z _ pc op site pub slot off ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    refine .step o (pub.atView site.stable) t.1.1 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => (slot c _).page⟩,
        fun c => .inl fun _ hb act => step.protectedStep site (slot c) (off c) hb act⟩)
      ip g fun sample _ => ih sample

theorem CodeCheck.slotEdge (h : CodeCheck D J w e sig (WithRx (TameKcS C K D J w e sig)) k a c o) :
    SlotEdge C D J w e sig k a c o :=
  h.1.2.1.2

theorem CodeCheck.dropSlot (h : CodeCheck D J w e sig (WithRx (TameKcS C K D J w e sig)) k a c o) :
    CodeCheck D J w e sig (WithRx (TameKcR C K e sig)) k a c o :=
  ⟨⟨h.1.1,h.1.2.1.1,h.1.2.2⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
