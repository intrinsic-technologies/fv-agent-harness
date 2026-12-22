import Kernel.Proofs.RamfsState
import Kernel.Proofs.IngressRunSetup
import Kernel.Proofs.RegistryFree

namespace Kernel.Proofs.Direct.Ramfs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {len k : Nat} {m n : Ram} {x y : View} {a b : PlatformState}
  {e : PlatformEnv} {sig : SignalSchedule}

theorem metadata_inputs (p : Addr) (hp : metadata p) : Inputs p := by
  left
  rcases hp with nodes | globals | maps
  · exact .inl (by unfold Window at nodes; omega)
  · exact .inl (by unfold Window at globals; omega)
  · exact Allocation.workspace p maps

theorem Installed.frame (h : Installed len m) (fr : Frame metadata m n) : Installed len n := by
  have nodes : Frame (Window 0x222ae0 0x206800) m n := fr.mono fun _ hp => .inl hp
  have vars : Frame (Window 0x4292e0 20) m n := fr.mono fun _ hp => .inr (.inl hp)
  have area : Inside (Window 0x4292e0 20) 0x4292e0 20 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨h.root.frame (nodes.mono ?_),h.secret.frame (nodes.mono ?_),
    h.key.frame (nodes.mono ?_),h.work.frame (nodes.mono ?_),
    h.maps.frame (fr.mono fun _ hp => .inr (.inr hp)),
    (nodes.load (n := 64) ?_).trans h.size,
    (vars.load (n := 64) (area.sub 0 8 (by decide))).trans h.next,
    (vars.load (n := 64) (area.sub 8 8 (by decide))).trans h.hint,
    (vars.load (n := 32) (area.sub 16 4 (by decide))).trans h.published,
    h.rest.frame nodes (by decide) ?_⟩
  all_goals simp [Inside,Window] <;> intros <;> omega

theorem Post.actual (h : Post len x y) (mt : Matches y (view a)) : Actual len x a := by
  have regs : a.cpu.GPR = y.regs := mt.regs
  exact ⟨mt.pc.trans h.pc,by rw [regs,h.sp],by rw [regs,h.bp],by rw [regs,h.bx],
    by rw [regs]; exact h.upper,h.installed.frame (mt.mem.mono metadata_inputs),
    (h.frame.mono fun _ hp => hp.2).trans (mt.mem.mono fun _ hp => hp.1)⟩

theorem Actual.returned (h : Actual len (view (traceWith e sig b k)) a)
    (q : Paging.Returned e sig b k (traceWith e sig b k)) :
    RunIngress.RamfsReturn e sig b a k := by
  refine ⟨q,h.pc,h.sp,h.bp.trans q.bp,h.frame.mono ?_,h.frame.mono ?_⟩
  · intro p hp
    refine ⟨by grind [Inputs],?_⟩
    unfold BootPT.area at hp
    unfold intact Allocation.Region Window
    omega
  · intro p hp
    unfold Window at hp
    exact ⟨.inl (.inl (by omega)),by unfold intact Allocation.Region Window; omega⟩

private theorem beforeNodes {p : Addr} (lo : 0x20d210 ≤ p.toNat) (hi : p.toNat < 0x222ae0) :
    Inputs p ∧ intact p :=
  ⟨.inl (.inl (by omega)),by unfold intact Allocation.Region Window; omega⟩

theorem Actual.empty (h : Actual len x a) (q : Kernel.Proofs.Registry.EmptyFiles x.ram) :
    Kernel.Proofs.Registry.EmptyFiles a.cpu.external := by
  apply q.of_frame h.frame
  intro p hp
  obtain ⟨lo,hi⟩ := Kernel.Proofs.Registry.file_bounds hp
  exact beforeNodes lo hi

theorem Actual.free (h : Actual len x a) (q : Kernel.Proofs.Registry.FreeSlots x.ram) :
    Kernel.Proofs.Registry.FreeSlots a.cpu.external := by
  apply q.frame
  apply h.frame.mono
  intro p hp
  obtain ⟨lo,hi⟩ := Kernel.Proofs.Registry.free_bounds hp
  exact beforeNodes (by omega) (by omega)

theorem Actual.pool (h : Actual len x a) (q : memLoad x.ram 0x20d000 64 = 0x100000000) :
    memLoad a.cpu.external 0x20d000 64 = 0x100000000 := by
  refine (h.frame.load ?_).trans q
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp at lo hi
  exact ⟨.inr (.inr (.inl (by unfold inData; omega))),
    by unfold intact Allocation.Region Window; omega⟩

end Kernel.Proofs.Direct.Ramfs
