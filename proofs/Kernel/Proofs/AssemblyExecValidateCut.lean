import Kernel.Proofs.AssemblyExecStartLookup
import Kernel.Proofs.ExecValidateReturnKeepArgs
import Kernel.Proofs.FamilyExecCommitValidateSource
import Kernel.Proofs.RoleLoaderValidatePlan
import Kernel.Proofs.ProcRecoveryPreserve
import Kernel.Proofs.AssemblyExecLookupPlan
import Kernel.Proofs.FamilyExecPreArgvStage

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (ExecClosed)
open SlotModel.HighCert (ExecTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View}

variable {m r : Ram} {rs : Direct.ProcessRun.Regs} {x y : View}

theorem savedOfKept (h : Frame PreKept (execStack rs m) r) : ExecFrame rs m r := by
  intro p hp
  unfold Window at hp
  exact h p ⟨SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),
    by unfold ExecPreScratch Window; omega⟩

theorem validateKept (h : AtValidate rs m n z)
    (out : ProcRecovery.Validate.ExecReturned rs z y)
    (fr : Frame PreKept (execStack rs r) m) :
    Frame PreKept (execStack rs r) y.ram := by
  refine fr.trans ((h.frame.mono ?_).trans (out.frame.mono ?_))
  · rintro p ⟨_,away⟩
    unfold ExecPreScratch Window at away
    unfold Window
    omega
  · exact fun _ hp => .inl hp.2

theorem validateArgs (h : AtValidate rs m n z)
    (out : ProcRecovery.Validate.ExecReturned rs z y) (args : ExecArgs m) : ExecArgs y.ram := by
  apply ExecArgs.frame (fun _ hp => .inr (.inr hp)) out.frame
  exact ExecArgs.frame (fun _ hp => by unfold Window at *; omega) h.frame args

theorem InodeSource.afterValidation (src : InodeSource m n)
    (words : Frame (Window 0x123fec0 24) m r)
    (records : Frame (Window 0x222ae0 0x206800) m r) : InodeSource r n := by
  obtain ⟨bound,kind,ino,zero,size⟩ := src
  have area : Inside (Window 0x123fec0 24) 0x123fec0 24 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨bound,(words.load (n := 32) (area.sub 0 4 (by decide))).trans kind,
    (words.load (n := 32) (area.sub 4 4 (by decide))).trans ino,
    (words.load (n := 64) (area.sub 8 8 (by decide))).trans zero,
    (words.load (n := 64) (area.sub 16 8 (by decide))).trans (size.trans ?_)⟩
  rw [BitVec.add_comm (0x222ae8 : Addr),size_addr n]
  have := inodeAddr_bounds bound
  have off : (inodeAddr n + 8).toNat = (inodeAddr n).toNat + 8 :=
    fieldAddr_toNat bound (c := 8) (by decide)
  exact (records.load ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩).symm

theorem validateSourceKept (small : n < 256) (h : AtValidate rs m n z)
    (out : ProcRecovery.Validate.ExecReturned rs z y) : InodeSource y.ram n := by
  apply (h.inodeSource small).afterValidation
  · exact out.frame.mono fun _ hp => .inr (.inl hp)
  · apply out.frame.mono
    intro p hp
    left
    unfold Window at hp
    unfold ExecPreScratch Window
    omega

theorem validateActual (valid : ExecValidated z.ram) (mt : Direct.Matches z x) :
    ExecValidated x.ram := by
  unfold ExecValidated at *
  have words : Frame (Window (0x123fec0 : Addr).toNat 24) z.ram x.ram := by
    apply mt.mem.mono
    intro p hp
    unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    exact SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
  rw [ProcRecovery.size_frame (src := 0x123fec0) words (by decide) (by decide)]
  refine ProcRecovery.validated_frame valid ?_ ?_ (by decide) (by decide)
  · apply mt.mem.mono
    intro p hp
    unfold ProcRecovery.scratch Window at hp
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  · apply mt.mem.mono
    intro p hp
    unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    exact SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))

theorem cutActual (route : ExecRoute i (view a) u)
    (cut : AtCut u.regs m z) (fr : Frame PreKept (execStack u.regs u.ram) m)
    (args : ExecArgs m) (valid : ExecValidated m) (source : InodeSource m n)
    (mt : Direct.Matches z (view c)) :
    Ready i u.regs (view c).ram (view c) ∧ InodeSource (view c).ram n := by
  rw [← cut.ram] at fr args valid source
  have moved := fr.trans (mt.mem.mono fun _ hp => hp.1)
  have saved := savedOfKept moved
  obtain ⟨caller,ret⟩ := routeCaller route
  have src : InodeSource (view c).ram n := by
    apply source.afterValidation
    · apply mt.mem.mono
      intro p hp
      unfold Window at hp
      exact SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
    · apply mt.mem.mono
      intro p hp
      unfold Window at hp
      exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  refine ⟨⟨mt.pc.trans cut.pc,?_,?_,?_,?_,saved.rebase,(saved.words ret).retWord,
    ⟨n,src⟩,validateActual valid mt,?_,Frame.refl _⟩,src⟩
  · rw [mt.regs]; exact cut.sp
  · rw [mt.regs]; exact cut.bp
  · rw [mt.regs]; exact cut.bx.trans caller
  · rw [mt.regs]; exact ⟨cut.zero,cut.r15⟩
  · refine ExecArgs.frame ?_ mt.mem args
    intro p hp
    unfold Window at hp
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
