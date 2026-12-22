import Kernel.Spec.CoveredRun.Run

set_option autoImplicit false

namespace Kernel.Spec.CoveredRun
open Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Platform Kernel.Spec.Statement

/-- Kind 3 is the read end and kind 4 is the write end. Slot 0 is the service,
slot 1 is tools and slot 2 is the controller. -/
def OwnsBootPipeEnd (i : Fin 16) (p kind : Nat) : Prop :=
  (p = 0 ∧ ((kind = 3 ∧ i = 0) ∨ (kind = 4 ∧ i = 2))) ∨
  (p = 1 ∧ ((kind = 3 ∧ i = 2) ∨ (kind = 4 ∧ i = 0))) ∨
  (p = 2 ∧ ((kind = 3 ∧ i = 1) ∨ (kind = 4 ∧ i = 2))) ∨
  (p = 3 ∧ ((kind = 3 ∧ i = 2) ∨ (kind = 4 ∧ i = 1)))

/-- Process state 1 is runnable. Bit 17 of a descriptor is the kernel's close-on-exec flag. -/
def RoleRights {a : KernelArtifact} (r : Run a) (t : Nat) : Prop :=
  let lm := KernelLinkMap.pinned
  let b := r.state t
  let m := b.cpu.external
  b.cpu.CPL = 3 →
    (∃ i, Transport.active b i ∧ Transport.procField lm b i lm.procStateOff = 1 ∧
      userMappingsConfined b i ∧ ramReadU32 m lm.currentSlotAddr = i.val.toUInt32) ∧
    ∀ i, Transport.live lm b i →
      (i.val < 3 → Transport.original lm r.state t i) ∧
      (i ≠ 0 → Transport.procField lm b i lm.procNetCapOff = 0) ∧
      (i = 0 ∨ i = 2 →
        Transport.procField lm b i lm.procFsCapOff = 0 ∧
        Transport.procField lm b i lm.procCanForkOff = 0) ∧
      ∀ fd : Fin 32,
        let f := Transport.fdAddr lm i fd
        let n := (ramReadU16 m f).toNat
        let o := Transport.openFileAddr lm (n - 1)
        let kind := (ramReadU32 m (o + 4)).toNat
        let p := (ramReadU32 m (o + 8)).toNat
        n ≤ 128 ∧
        (n ≠ 0 → (kind = 3 ∨ kind = 4) → Transport.bootPipe lm r.state t p →
          OwnsBootPipeEnd i p kind ∧ (ramReadU32 m f &&& 0x20000) = 0x20000)

end Kernel.Spec.CoveredRun
