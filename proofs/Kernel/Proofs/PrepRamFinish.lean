import Kernel.Proofs.PrepRamKeep
import Kernel.Proofs.Startup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure Finished (m u : Ram) : Prop where
  frame : Frame (fun p => ¬ Window 0x1220000 0x20000 p ∧ ¬ PrepNmi.Scratch false p) m u
  zero : ∀ p : Addr, 0x1220000 ≤ p.toNat → p.toNat < 0x123fff8 → peek u p = some 0
  ret : WordAt u 0x123fff8 0x20039c

variable {m r u original z : Ram} {s : GrubBoot.State} {key : Addr} {w : InitialWorld}
  {e : PlatformEnv} {l : Loader} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem finish
    (rep : Frame (fun p => ¬ Window 0x1220000 0x20000 p ∧ ¬ PrepNmi.Scratch false p) m r)
    (filled : Bytes r 0x1220000 0x20000 (fun _ => 0))
    (final : Frame (fun p => ¬ PrepNmi.Scratch false p) (memStore r 0x123fff8 (0x20039c#64)) u) :
    Finished m u := by
  have below : Frame (Outside 0x123fff8 0x1240000) r (memStore r 0x123fff8 (0x20039c#64)) := by
    apply Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
    intro p hp lo hi
    change 0x123fff8 ≤ p.toNat at lo
    change p.toNat < 0x1240000 at hi
    unfold Outside at hp
    omega
  have sep (p : Addr) (lo : 0x1220000 ≤ p.toNat) : ¬ PrepNmi.Scratch false p := by
    change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
    omega
  refine ⟨rep.trans ((below.mono ?_).trans (final.mono fun _ hp => hp.2)),?_,
    (WordAt.write _ _ _).frame final ?_⟩
  · intro p hp
    have out := hp.1
    unfold Window at out
    unfold Outside
    omega
  · intro p lo hi
    rw [final p (sep p lo),below p (.inl hi)]
    have zero := filled (p.toNat - 0x1220000) (by omega)
    rw [Nat.add_sub_cancel' lo,BitVec.ofNat_toNat,BitVec.setWidth_eq] at zero
    exact zero
  · intro i hi
    apply sep
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem Finished.stack (f : Finished m u) (boot : Booted pin w e b) :
    Frame (Window 0x1220000 0x20000) b.cpu.external u := by
  have args := boot_args boot
  intro p hp
  by_cases lo : p.toNat < 0x123fff8
  · exact (f.zero p hp.1 lo).trans (args.stack p hp.1 lo).symm
  · have endWord : (PhysRange.mk 0x123fff8 8).contains p := by
      change 0x123fff8 ≤ p.toNat ∧ p.toNat < 0x1240000
      exact ⟨Nat.le_of_not_lt lo,hp.2⟩
    obtain ⟨i,hi,rfl⟩ := LoaderSpan.offset endWord
    exact (f.ret i hi).trans (args.ret i hi).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem Finished.keep (f : Finished s.cpu.external u) (c : AtClear r key s)
    (image : Frame Keep m r) : Frame (fun p => Keep p ∧ Outside 0x20d20c 0x20d210 p) m u := by
  apply (c.keep image).trans
  apply f.frame.mono
  intro p hp
  refine ⟨?_,hp.1.1⟩
  have out := hp.1.stack
  unfold Outside at out
  unfold Window
  omega

theorem Finished.model (f : Finished s.cpu.external u) (c : AtClear r key s)
    (tags : Tags l r) (boot : Booted pin w e b) :
    Frame (Window 0x20d208 8) b.cpu.external u := by
  apply (c.model tags boot).trans
  apply f.frame.mono
  intro p hp
  change ¬ Window 0x1220000 0x20000 p ∧ ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
  unfold Window at *
  omega

theorem Finished.placed (f : Finished s.cpu.external u) (c : AtClear r key s)
    (input : l.Valid w e z) (k : PrepMemory.Placed w l e original r) :
    PrepMemory.Placed w l e original u := by
  apply (c.placed input k).frame
  apply f.frame.mono
  intro p hp
  have off := hp.zone input
  change ¬ Window 0x1220000 0x20000 p ∧ ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
  unfold PrepMemory.away at off
  unfold Window
  omega

end Kernel.Proofs.Direct.PrepRam
