import Kernel.Proofs.AssemblyExecRebase
import Kernel.Proofs.AssemblyExecLookup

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

omit [Kernel.Proofs.NetworkConfig] in
theorem resolveStores (rs : Direct.ProcessRun.Regs) (m : Ram) :
    Frame (fun p => ¬ Window 0x123fe68 56 p) (execStack rs m) (resolveFrame rs m) := by
  unfold resolveFrame
  iterate 5
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    case refine_2 => simp [Window]; intros; omega
  exact Frame.refl _

omit [Kernel.Proofs.NetworkConfig] in
theorem lookupRegisters (h : AtResolveUser rs m z)
    (fr : Frame (fun p => Inputs p ∧ LookupKeep p) z.ram r) : ExecFrame rs m r := by
  have push : Frame (Window 0x123fee8 0x38) (execStack rs m) (resolveFrame rs m) := by
    exact (resolveStores rs m).mono fun p hp => by unfold Window at *; omega
  rw [h.ram] at fr
  apply push.trans
  apply fr.mono
  intro p hp
  unfold Window at hp
  exact ⟨SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),
    by unfold LookupKeep Window; omega⟩

theorem lookupMemory (mt : Direct.Matches z (view a)) (cm : CallMem i (view a).ram)
    (fr : Frame (fun p => Inputs p ∧ LookupKeep p) z.ram d.cpu.external)
    (sel : Selected w e i d) : CallMem i d.cpu.external := by
  refine ⟨cm.layout.frame ?_,sel.image.slots i,sel.memory.slots i⟩
  intro p hp
  unfold Direct.UserMap.layoutArea Window at hp
  have inp : Inputs p := .inr (.inr (.inl (by unfold inData; omega)))
  exact (fr p ⟨inp,by unfold LookupKeep Window; omega⟩).trans (mt.mem p inp).symm

def inodeReset (m : Ram) (n : Nat) := resetArgs (memStore m 0x123fedc (BitVec.ofNat 32 n))

omit [Kernel.Proofs.NetworkConfig] in
theorem inodeResetKeep (m : Ram) (n : Nat) :
    Frame (fun p => ¬ Window 0x123fedc 4 p ∧ ¬ Window 0x210b10 16 p) m (inodeReset m n) := by
  direct_frame [inodeReset,resetArgs]

theorem lookupReset (cm : CallMem i d.cpu.external) (saved : ExecFrame rs m d.cpu.external)
    (sel : Selected w e i d) (n : Nat) :
    CallMem i (inodeReset d.cpu.external n) ∧ ExecFrame rs m (inodeReset d.cpu.external n) ∧
      ∀ j, j < 8 → (peek (inodeReset d.cpu.external n) (0x123fec0 + bump j)).isSome := by
  have keep := inodeResetKeep d.cpu.external n
  refine ⟨cm.frame (keep.mono ?_),saved.after (keep.mono ?_),?_⟩
  · intro p hp
    unfold ExecWin Window at hp
    unfold Window
    omega
  · intro p hp
    unfold Window at hp
    unfold Window
    omega
  · have area : Inside (fun p => Inputs p ∧ ¬ Window 0x123fedc 4 p ∧ ¬ Window 0x210b10 16 p)
        0x123fec0 8 := by
      refine ⟨by decide,by decide,?_⟩
      intro p lo hi
      simp only [BitVec.reduceToNat] at lo hi
      exact ⟨SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),
        by unfold Window; omega⟩
    intro j hj
    have hp := area.byte j hj
    change (peek (inodeReset d.cpu.external n) (0x123fec0 + BitVec.ofNat 64 j)).isSome
    rw [keep _ hp.2]
    exact sel.ready.present _ hp.1

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
