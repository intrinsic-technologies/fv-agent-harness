import Kernel.Proofs.ProcessPipeCallSegment
import Kernel.Proofs.UserImageRunActual

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {j l n : Nat}
  {b a c start : PlatformState} {p : Fin 16} {o : StepObs}

def ReadSaved (p : Fin 16) (d : Addr) : Prop :=
  (∃ i, UserState.Reads i d) ∨
    (FsRun.Records d ∧ ¬ Window (Pipe.headAddr p).toNat 8 d)

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadAvoid.protect (avoid : ReadAvoid K p) : ReadAvoid (fun d => K d ∨ ReadSaved p d) p := by
  have head := Pipe.head_nat p
  have count := Pipe.count_nat p
  constructor
  · rintro d (old | ⟨_,slot⟩ | ⟨records,_⟩)
    · exact avoid.nmi d old
    · have := slot.bounds
      rw [InterruptFrame.inside]
      omega
    unfold FsRun.Records at records
    rw [InterruptFrame.inside]
    omega
  · intro i hi
    have := addr_sum (Pipe.headAddr p) i (by omega)
    rintro (old | ⟨_,slot⟩ | ⟨_,away⟩)
    · exact avoid.head i hi old
    · have := slot.bounds
      omega
    exact away ⟨by omega,by omega⟩
  intro i hi
  have := addr_sum (Pipe.countAddr p) i (by omega)
  rintro (old | ⟨_,slot⟩ | ⟨_,away⟩)
  · exact avoid.count i hi old
  · have := slot.bounds
    omega
  exact away ⟨by omega,by omega⟩

def SavedCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (p : Fin 16) :
    Check := fun j a c o =>
  ConsumeCheck C K J w e sig b p j a c o ∧ Frame (ReadSaved p) a.cpu.external c.cpu.external

theorem savedSpan (path : Span e sig (SavedCheck C K J w e sig b p) j a l c) :
    Frame (ReadSaved p) a.cpu.external c.cpu.external :=
  path.fold (fun _ d => Frame (ReadSaved p) a.cpu.external d.cpu.external) (.refl _)
    fun _ _ _ _ old _ h => old.trans h.2

end Kernel.Proofs.Direct.SlotModel.SysTransition
