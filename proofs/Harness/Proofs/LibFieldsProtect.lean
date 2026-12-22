import Harness.Proofs.LibFieldsBounds
import Harness.Proofs.LibFieldsHelperSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open _root_.Harness.Spec.ServiceSlot (SlotCPU Word pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.Machine (gpr memLoad)
open JobChannel.Broker.Linked
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t : SlotCPU} {o : Object} {lo hi off : Nat}

theorem Apart.outside (safe : hi ≤ 0x100060130 ∨ 0x100160390 ≤ lo) : Apart s lo hi := by
  intro p idx tracked live
  obtain ⟨low,high⟩ := Object.extent live
  have fit := (Object.layout tracked).2
  rw [Object.address live tracked]
  omega

theorem Apart.arena (endHeap : hi ≤ 0x100160130)
    (apart : ∀ x : Word, (Object.handshake x).current s →
      hi ≤ x.toNat ∨ x.toNat + 0x528 ≤ lo) : Apart s lo hi := by
  intro p idx tracked live
  rw [Object.address live tracked]
  have fit := (Object.layout tracked).2
  cases p with
  | stream => exact .inl (Nat.le_trans endHeap (Nat.le_add_right _ _))
  | config =>
    exact .inl (Nat.le_trans endHeap (Nat.le_trans
      (by decide : 0x100160130 ≤ Object.config.base.toNat) (Nat.le_add_right _ _)))
  | handshake x =>
    have miss := apart x live
    change idx + 8 ≤ 0x528 at fit
    change hi ≤ x.toNat + idx ∨ x.toNat + idx + 8 ≤ lo
    omega

theorem Apart.respects (h : Apart s lo hi) : Respects s lo hi :=
  fun p idx tracked live _ => h p idx tracked live

theorem Respects.outside (safe : hi ≤ 0x100060130 ∨ 0x100160390 ≤ lo) :
    Respects s lo hi :=
  (Apart.outside (s := s) safe).respects

theorem Respects.object (live : o.current s) (low : o.base.toNat ≤ lo)
    (high : hi ≤ o.base.toNat + o.size)
    (localWrites : ∀ idx ∈ o.tracked, ¬ o.writer idx s →
      hi ≤ o.base.toNat + idx ∨ o.base.toNat + idx + 8 ≤ lo) : Respects s lo hi := by
  intro p idx tracked point notWriter
  rw [Object.address point tracked]
  by_cases eq : o = p
  · subst p
    exact localWrites idx tracked notWriter
  · have apart := Object.separate live point eq
    have fit := (Object.layout tracked).2
    omega

theorem Respects.word (live : o.current s) (aligned : off % 8 = 0)
    (fit : off + 8 ≤ o.size) (low : o.base.toNat + off ≤ lo)
    (high : hi ≤ o.base.toNat + off + 8) (allowed : off ∈ o.tracked → o.writer off s) :
    Respects s lo hi := by
  apply Respects.object live (by omega) (by omega)
  intro idx tracked other
  have ne : off ≠ idx := by
    intro eq
    subst idx
    exact other (allowed tracked)
  have boundary := (Object.layout tracked).1
  omega

theorem Respects.arena (endHeap : hi ≤ 0x100160130)
    (apart : ∀ x : Word, (Object.handshake x).current s →
      hi ≤ x.toNat ∨ x.toNat + 0x528 ≤ lo) : Respects s lo hi :=
  (Apart.arena endHeap apart).respects

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
