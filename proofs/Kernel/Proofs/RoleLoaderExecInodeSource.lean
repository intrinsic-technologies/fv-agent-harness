import Kernel.Proofs.FsRunReadSource
import Kernel.Proofs.FsRunHandoff

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def SourceBytes (p : Addr) : Prop :=
  (0x20d000 ≤ p.toNat ∧ p.toNat < 0x629300) ∨ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.contains p

variable {w : InitialWorld} {x x' : View} {n : Nat}

theorem Source.frame (h : Source w x n) (fr : Frame SourceBytes x.ram x'.ram) : Source w x' n := by
  have md : Frame Metadata x.ram x'.ram := by
    apply fr.mono
    intro p hp
    left
    rcases hp with hp | hp
    · unfold Window at hp
      omega
    · omega
  have agree := metadata_agreement md
  have files : ∀ k, k < 128 → ¬ (ofKind x'.ram k = 1 ∧ ofObj x'.ram k = 2) := by
    intro k hk eq
    have a := ofileAddr_toNat hk
    have kindAt : Inside SourceBytes (ofileAddr k + 4) (32/8) := by
      have e : (ofileAddr k + 4).toNat = 0x211d60 + 24*k + 4 := by
        rw [show (4 : Addr) = BitVec.ofNat 64 4 from rfl,addr_sum _ _ (by rw [a]; omega),a]
      refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => .inl ⟨by omega,by omega⟩⟩
    have objAt : Inside SourceBytes (ofileAddr k + 8) (32/8) := by
      have e : (ofileAddr k + 8).toNat = 0x211d60 + 24*k + 8 := by
        rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [a]; omega),a]
      refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => .inl ⟨by omega,by omega⟩⟩
    have kind : ofKind x'.ram k = ofKind x.ram k := fr.load kindAt
    have obj : ofObj x'.ram k = ofObj x.ram k := fr.load objAt
    exact h.key.no_fd k hk ⟨kind ▸ eq.1,obj ▸ eq.2⟩
  have baseAt : Inside SourceBytes 2150400 (64/8) :=
    ⟨by decide,by decide,fun p lo hi => by
      simp only [BitVec.reduceToNat] at lo hi
      exact .inl ⟨by omega,by omega⟩⟩
  refine ⟨h.bound,h.ordinary,h.fs.of_agreeOn agree,protected_after_files h.key agree files,?_,?_⟩
  · intro p hp
    rw [show PhysicalMemory.read x'.ram p = PhysicalMemory.read x.ram p from fr p (.inr hp)]
    exact h.pool p hp
  · exact (fr.load baseAt).trans h.base

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
