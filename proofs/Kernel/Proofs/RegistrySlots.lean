import Kernel.Proofs.RegistryNicFrame
import Kernel.Proofs.RunColdRetention

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure SlotMemory (m : Ram) : Prop where
  image : UserState.Image m
  holes : UserAccess.Holes m
  backed : ∀ i, UserRun.SlotBacked m i

def slotBytes (p : Addr) : Prop :=
  UserState.Protected p ∨ ∃ i, (c6iMetalLayout.slotRange i).contains p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {m n : Ram} {p : Addr} {s : Fin 16} {j k : Nat}
  {x y : View} {stk : Addr} {rs : Regs}

omit [Kernel.Proofs.NetworkConfig] in
theorem SlotMemory.tree (h : SlotMemory m) (i : Fin 16) : UserState.Tree m i :=
  h.image.slots i

omit [Kernel.Proofs.NetworkConfig] in
theorem SlotMemory.frame (h : SlotMemory m) (f : Frame slotBytes m n) : SlotMemory n :=
  ⟨h.image.frame (f.mono fun _ => Or.inl),
   h.holes.frame (f.mono fun _ hp => .inl (.inl hp.area)),
   fun i => (h.backed i).frame (f.mono fun _ hp => .inr ⟨i,hp⟩)⟩

theorem cold_backed (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b k c) (i : Fin 16) :
    UserRun.SlotBacked c.cpu.external i := by
  apply (UserRun.SlotBacked.boot hb i).frame
  apply (RunCold.retained hb atC.path).mono
  intro p hp
  have := UserState.slot_high (s := i) hp
  unfold RunMac.LocalStore Workspace
  rw [InterruptFrame.inside]
  omega

theorem SlotMemory.cold (hb : Booted pin w e b) (exit : Paging.Exit w e sig b j)
    (atC : ColdPhase.At w e sig b k c)
    (keep : Frame BootPT.area (traceWith e sig b j).cpu.external c.cpu.external) :
    SlotMemory c.cpu.external :=
  ⟨.of_tables (exit.2.2.2.tables.frame keep) atC.context.tables.installed,
    (RunCold.holes hb exit).frame (keep.mono fun _ hp => hp.area),cold_backed hb atC⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_bounds (hp : slotBytes p) :
    (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1208000) ∨ 0x1a00000 ≤ p.toNat := by
  rcases hp with (pt | desc) | ⟨i,slot⟩
  · exact .inr pt.1
  · exact .inl desc
  · have := UserState.slot_high slot
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_fixed (hw : valid w) (hp : slotBytes p) : nicFixed w p := by
  have outside : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    rcases hp with prot | ⟨i,slot⟩
    · exact prot.off_nic hw
    · exact fun hit => RunSecurity.nic_outside_slot hw hit i slot
  have := slot_bounds hp
  refine ⟨⟨?_,fun hit => outside (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩,
    outside,by unfold Window; omega,by unfold Window; omega⟩
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem SlotMemory.nic_init (h : SlotMemory m) (hw : valid w) (f : Frame (nicFixed w) m n) :
    SlotMemory n :=
  h.frame (f.mono fun _ => slot_fixed hw)

omit [Kernel.Proofs.NetworkConfig] in
theorem SlotMemory.stable (h : SlotMemory m) (hw : valid w) (f : Frame (Resume.StableByte w) m n) :
    SlotMemory n :=
  h.frame (f.mono fun _ hp => (slot_fixed hw hp).1)

end Kernel.Proofs.Registry
