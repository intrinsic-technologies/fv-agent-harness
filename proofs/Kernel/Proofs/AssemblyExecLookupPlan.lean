import Kernel.Proofs.AssemblyExecLookupTail
import Kernel.Proofs.AssemblyExecLookupSaved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {i : Fin 16}

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {z x y : View}

variable {d : PlatformState} {r : Ram}

open Kernel.Proofs.KernelObjects.Ramfs

def PreKept (p : Addr) := Inputs p ∧ ¬ ExecPreScratch p

omit [Kernel.Proofs.NetworkConfig] in
theorem lookupKept (h : AtResolveUser rs m z)
    (fr : Frame (fun p => Inputs p ∧ LookupKeep p) z.ram r) :
    Frame PreKept (execStack rs m) r := by
  have small := resolveStores rs m
  rw [h.ram] at fr
  refine (small.mono ?_).trans (fr.mono ?_)
  · rintro p ⟨_,away⟩
    unfold ExecPreScratch Window at away
    unfold Window
    omega
  · rintro p ⟨inp,away⟩
    refine ⟨inp,?_⟩
    unfold ExecPreScratch Window at away
    unfold LookupKeep Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem lookupMode (fr : Frame PreKept (execStack rs m) r) (key : inoMode m 2 = 0x8100) :
    inoMode r 2 = 0x8100 := by
  have pos : (inodeAddr 2 + 16#64).toNat = 0x226bc0 := by decide +kernel
  have inside : Inside (fun p => PreKept p ∧ ¬ Window 0x123fee8 48 p) (inodeAddr 2 + 16#64) 4 := by
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    refine ⟨⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩,?_⟩
    · unfold ExecPreScratch Window
      omega
    · unfold Window
      omega
  exact (fr.load (n := 32) (inside.mono fun _ hp => hp.1)).trans
    (((execStack_frame rs m).load (n := 32) (inside.mono fun _ hp => hp.2)).trans key)

def LookupOut (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m : Ram) : Resume.Post := fun _ c =>
  Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ y, Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external ∧
    ((∃ v, AtRefusal rs v y ∧ v ≠ KernelObjects.Dispatch.kBlock ∧ Frame PreKept (execStack rs m) y.ram) ∨
    ∃ n t, n < 256 ∧ n ≠ 2 ∧ AtArgv rs t y ∧ memLoad t 0x123fedc 32 = BitVec.ofNat 32 n ∧
      Frame PreKept (execStack rs m) t ∧ ExecFrame rs m (resetArgs t) ∧
      CallMem i (resetArgs t) ∧ ∀ j, j < 8 → (peek (resetArgs t) (0x123fec0 + bump j)).isSome)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
