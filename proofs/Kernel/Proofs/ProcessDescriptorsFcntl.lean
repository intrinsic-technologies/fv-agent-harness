import Kernel.Proofs.ProcessDescriptorsFrame
import Kernel.Proofs.SysCallFcntlOutside
import Kernel.Proofs.ColdGuardSlotFcntlChannels

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.FsRun (RuntimeTables KeepsPipe)

variable {a : KernelArtifact} {w : InitialWorld} {t : TraceStates} {k l : Nat} {p : Fin 16}

theorem Fixed.rebound (h : Fixed a t k) (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior t k l) (caller : BlockFrame.Mutator t p l)
    (keep : ∀ r, Transport.bootPipe link t k r → KeepsPipe t k l r)
    (own : ∀ f : Nat, ∃ u, u < k ∧ Call a t p u ∧ Rebinds (t u) f)
    (fd : ∀ (q : Slot) (f : Fin 32), q ≠ p →
      ramReadU32 (t l).cpu.external (Transport.fdAddr link q f) =
        ramReadU32 (t k).cpu.external (Transport.fdAddr link q f))
    (kindW : ∀ o : Fin 128, ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 4) =
      ramReadU32 (t k).cpu.external (Transport.openFileAddr link o.val + 4))
    (objW : ∀ o : Fin 128, ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 8) =
      ramReadU32 (t k).cpu.external (Transport.openFileAddr link o.val + 8))
    (rt : RuntimeTables w (t l).cpu.external)
    (copy : ProcessFiles.Copyable (t l).cpu.external)
    (service : ServiceNoFile.Safe (t l).cpu.external) : Fixed a t l := by
  have tracked : BlockFrame.History t l := by
    apply h.history.step le inside
    intro q j _ lt old
    refine BlockFrame.Same.of_keep le (fun f => fd q f (caller.other lt old)) ?_ keep
    intro f o _
    unfold FsRun.fileKind FsRun.object
    rw [Nat.add_sub_cancel,kindW o,objW o]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,tracked,copy,service⟩
  intro q f orig nz hist
  by_cases hq : q = p
  · subst hq
    exfalso
    obtain ⟨u,lt,c,r⟩ := own f.val
    exact hist u (by omega) c r
  obtain ⟨pp,write,idx,boot,o,oi,⟨num,_⟩,kind,obj⟩ :=
    h.bound q f (original_prior orig seen le) nz (fun u lt c => hist u (by omega) c)
  have numL : (ramReadU16 (t l).cpu.external (Transport.fdAddr link q f)).toNat = o.val + 1 := by
    rw [FsRun.fd_low,fd q f hq,← FsRun.fd_low]
    exact num
  exact ⟨pp,write,idx,FsRun.boot_after boot le (keep _ boot),o,oi,
    ⟨numL,rt.balanced.holds q f o numL⟩,(kindW o).trans kind,by rw [objW o]; exact obj⟩

end Kernel.Proofs.Direct.ProcessDescriptors

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.Schedule (OutsideTF procTF_nat)

omit [Kernel.Proofs.NetworkConfig] in
theorem Outside.fdWord {i : Fin 16} {m n : Ram} (fr : Frame (Outside i) m n)
    (q : Fin 16) (f : Fin 32) (ne : q ≠ i) :
    ramReadU32 n (Transport.fdAddr Direct.FsRun.lm q f) =
      ramReadU32 m (Transport.fdAddr Direct.FsRun.lm q f) := by
  apply LoaderSpan.word32 fr
  intro r hr
  have base : (Transport.fdAddr Direct.FsRun.lm q f).toNat = 0x20d210 + 912*q.val + 776 + 4*f.val :=
    Kernel.Proofs.Direct.FsRecovery.descriptor_nat q f
  have hqi : q.val ≠ i.val := fun b => ne (Fin.ext b)
  have := q.isLt
  have := i.isLt
  have := f.isLt
  have tfi := procTF_nat i
  have e : (Transport.fdAddr Direct.FsRun.lm q f + BitVec.ofNat 64 r).toNat =
      0x20d210 + 912*q.val + 776 + 4*f.val + r := by
    rw [addr_sum _ _ (by omega),base]
  refine ⟨Workspace.input (.inl (by omega)),?_⟩
  outside_tac

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
