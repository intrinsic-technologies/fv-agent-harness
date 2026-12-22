import Kernel.Proofs.RegistryPCMx
import Kernel.Proofs.RegistryNic
import Kernel.Proofs.SlotModelTrapGuard
import Kernel.Proofs.ScheduleRunMode

namespace Kernel.Proofs.Registry.PC.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

abbrev kept (p : Addr) := roleBytes p ∨ fileBytes p

theorem kept_input {p : Addr} (hp : kept p) : Inputs p := by
  rcases hp with role | files
  · exact loading_input (.inl role)
  · exact loading_input (.inr (.inl files))

abbrev Cert := AvoidCert kept (PC.Site Mx.Fixed)

theorem empty (_ : Sample) : Avoids kept [] := .nil

theorem Cert.silent {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (silent : ∀ s, Avoids kept (op.eval x s).write.journal)
    (site : PC.Site Mx.Fixed pc op) (ip : x.pc = pc) (ok : op.guard x)
    (next : ∀ s, Cert n ((op.eval x s).apply x) Q) : Cert (n+1) x Q :=
  .issue site ip ok silent next

theorem Cert.done {x : View} {Q : View → Prop} (h : Q x) : Cert 0 x Q :=
  AvoidCert.done h

section
variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem Cert.bind (h : Cert n x Q) (next : ∀ y, Q y → Cert m y R) :
    Cert (n+m) x R := AvoidCert.bind h next

theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) : Cert n x R :=
  AvoidCert.weaken h f

theorem Cert.mx (h : Cert n x Q) : PC.Cert Mx.Fixed n x Q := by
  induction h with
  | done ok => exact .done ok
  | issue site pc guard _ _ ih => exact .issue site pc guard ih
end

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Window at hp
    rcases hit with role | files
    · have := role_below role
      omega
    · have := file_bounds files
      omega

theorem mode (i : Fin 16) (v : BitVec 32) :
    Avoids kept (Write.store (SlotModel.Schedule.modeAddr i) v).journal := by
  have lo := SlotModel.Schedule.mode_nat i
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp
      omega

end Kernel.Proofs.Registry.PC.Journal
