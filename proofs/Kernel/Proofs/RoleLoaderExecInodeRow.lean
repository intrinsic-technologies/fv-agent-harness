import Kernel.Proofs.RoleLoaderExecInodeLoop
import Kernel.Proofs.ProcRecoveryLoadMapped
import Kernel.Proofs.FsRunHandoff

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def SourceBytesOutsideProcesses (p : Addr) : Prop :=
  Window 0x20d000 8 p ∨ (0x211d60 ≤ p.toNat ∧ p.toNat < 0x212960) ∨
    (0x222ae0 ≤ p.toNat ∧ p.toNat < 0x629300) ∨
    Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.contains p

variable {w : InitialWorld} {x x' : View} {n : Nat}

theorem Source.frameOutsideProcesses (h : Source w x n) (fr : Frame SourceBytesOutsideProcesses x.ram x'.ram) : Source w x' n := by
  have md : Frame Metadata x.ram x'.ram := by
    apply fr.mono
    intro p hp
    rcases hp with hp | hp
    · exact .inl hp
    · exact .inr (.inr (.inl hp))
  have agree := metadata_agreement md
  have files : ∀ k, k < 128 → ¬ (ofKind x'.ram k = 1 ∧ ofObj x'.ram k = 2) := by
    intro k hk eq
    have a := ofileAddr_toNat hk
    have kindAt : Inside SourceBytesOutsideProcesses (ofileAddr k + 4) (32/8) := by
      have e : (ofileAddr k + 4).toNat = 0x211d60 + 24*k + 4 := by
        rw [show (4 : Addr) = BitVec.ofNat 64 4 from rfl,addr_sum _ _ (by rw [a]; omega),a]
      refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
    have objAt : Inside SourceBytesOutsideProcesses (ofileAddr k + 8) (32/8) := by
      have e : (ofileAddr k + 8).toNat = 0x211d60 + 24*k + 8 := by
        rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [a]; omega),a]
      refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
    have kind : ofKind x'.ram k = ofKind x.ram k := fr.load kindAt
    have obj : ofObj x'.ram k = ofObj x.ram k := fr.load objAt
    exact h.key.no_fd k hk ⟨kind ▸ eq.1,obj ▸ eq.2⟩
  have baseAt : Inside SourceBytesOutsideProcesses 2150400 (64/8) :=
    ⟨by decide,by decide,fun p lo hi => by
      simp only [BitVec.reduceToNat] at lo hi
      exact .inl ⟨by omega,by omega⟩⟩
  refine ⟨h.bound,h.ordinary,h.fs.of_agreeOn agree,protected_after_files h.key agree files,?_,?_⟩
  · intro p hp
    rw [show PhysicalMemory.read x'.ram p = PhysicalMemory.read x.ram p from fr p (.inr (.inr (.inr hp)))]
    exact h.pool p hp
  · exact (fr.load baseAt).trans h.base

end Kernel.Proofs.Direct.SlotModel.FsRun.Read

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
slot_rule ProcRecovery.Load.statusFrame
slot_rule ProcRecovery.Load.status
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {s src info : Addr} {n j : Nat}
  {x y z x0 : View} {w : InitialWorld} {D : Addr → Prop} {m t q a b : Ram}

theorem ITransfer.delta (h : Caller i s src info x) (f : ITransfer i s m t)
    (sp : Space i m) (tab : Frame UserState.Protected a m) : Delta i s m a t := by
  have tables := f.tables h
  have := h.low
  refine ⟨f.space h sp,f.frame.mono ?_,tab.trans tables,fun im => im.frame tables,
    fun va sm old => old.frame sm (tables.mono fun p hp => .inl (UserState.pages_area i p hp))⟩
  rintro p (⟨stack,_,_,cell⟩ | ⟨win,_⟩)
  · refine ⟨?_,cell⟩
    intro hw
    apply stack
    unfold Window at *
    omega
  · have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
    have := h.stack
    have := h.dest
    have := h.high
    refine ⟨?_,?_⟩
    · intro hw
      unfold Window at *
      omega
    · unfold data Window at *
      omega

end Kernel.Proofs.Direct.ProcRecovery.Load
