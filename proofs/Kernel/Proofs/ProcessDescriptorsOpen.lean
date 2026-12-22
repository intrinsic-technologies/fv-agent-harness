import Kernel.Proofs.ServiceNoFileOpen
import Kernel.Proofs.BlockFrameInstall
import Kernel.Proofs.ProcessChildrenOpen
import Kernel.Proofs.ProcessDescriptorsFrame
import Kernel.Proofs.FsSyscallOpenChannels

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (openFile slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables KeepsPipe slot_read active_refs file_nat)
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen (OpenChan MadeKeep chanSame chanFd chanFile fdNat)

variable {a : KernelArtifact} {w : InitialWorld} {t : TraceStates} {k l : Nat} {p : Fin 16}

theorem Fixed.openChan (h : Fixed a t k) (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior t k l) (caller : BlockFrame.Mutator t p l)
    (made : OpenChan p (t k).cpu.external (t l).cpu.external)
    (rtk : RuntimeTables w (t k).cpu.external) (rt : RuntimeTables w (t l).cpu.external)
    (keep : ∀ r, Transport.bootPipe link t k r → KeepsPipe t k l r)
    (excluded : ∀ q : Fin 16, q.val < 3 → q ≠ 1 → q ≠ p) : Fixed a t l := by
  have tracked := h.history.openChan le inside caller made rtk keep
  have copy := h.copy.openChan rtk.balanced made (fun _ _ mk => mk.unmarked)
  have service := h.service.openChan rtk.balanced made excluded
  rcases made with same | ⟨d,j0,mk⟩
  · exact h.frame_span seen le inside keep (chanSame same)
  refine ⟨?_,tracked,copy,service⟩
  intro q f orig nz hist
  obtain ⟨pp,write,idx,boot,o,oi,⟨num,refs⟩,kind,obj⟩ :=
    h.bound q f (original_prior orig seen le) nz (fun u lt c => hist u (by omega) c)
  have slotK : slotNumber (t k).cpu.external q f = o.val + 1 := by
    rw [slot_read]; exact num
  have ne : q.val ≠ p.val ∨ f.val ≠ d.val := by
    by_cases eq : q = p ∧ f = d
    · obtain ⟨rfl,rfl⟩ := eq
      have z := mk.fresh
      rw [slotK] at z
      omega
    · by_cases a : q = p
      · exact .inr fun b => eq ⟨a,Fin.ext b⟩
      · exact .inl fun b => a (Fin.ext b)
  have used := active_refs rtk.balanced slotK
  have oj : o.val ≠ j0.val := by
    intro b
    have : o = j0 := Fin.ext b
    subst this
    exact used mk.free
  have ad : (Transport.fdAddr link q f).toNat = 0x20d210 + 912*q.val + 776 + 4*f.val := fdNat q f
  have adp : (Transport.fdAddr link p d).toNat = 0x20d210 + 912*p.val + 776 + 4*d.val := fdNat p d
  have ar : (Transport.openFileAddr link o.val).toNat = 0x211d60 + 24*o.val := file_nat o.isLt
  have hq := q.isLt
  have hf := f.isLt
  have hp := p.isLt
  have hd := d.isLt
  have ho := o.isLt
  have hj := j0.isLt
  have jne : o.val ≠ j0.val := oj
  have keepAt : ∀ x : Addr, ((Transport.fdAddr link q f).toNat ≤ x.toNat ∧
      x.toNat < (Transport.fdAddr link q f).toNat + 4) ∨
      ((Transport.openFileAddr link o.val).toNat ≤ x.toNat ∧
      x.toNat < (Transport.openFileAddr link o.val).toNat + 12) → MadeKeep p d j0.val x := by
    intro x hx
    rcases hx with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · refine ⟨(chanFd q f).2.2 x (by omega) (by omega),?_,?_⟩
      · unfold Window
        omega
      · unfold Window
        omega
    · refine ⟨(chanFile o).2.2 x (by omega) (by omega),?_,?_⟩
      · unfold Window
        omega
      · unfold Window
        omega
  have hw : ramReadU32 (t l).cpu.external (Transport.fdAddr link q f) =
      ramReadU32 (t k).cpu.external (Transport.fdAddr link q f) := by
    apply LoaderSpan.word32 mk.frame
    intro r hr
    apply keepAt
    left
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have numEq : ramReadU16 (t l).cpu.external (Transport.fdAddr link q f) =
      ramReadU16 (t k).cpu.external (Transport.fdAddr link q f) := by
    rw [FsRun.fd_low,hw,← FsRun.fd_low]
  have kindEq : ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 4) =
      ramReadU32 (t k).cpu.external (Transport.openFileAddr link o.val + 4) := by
    apply LoaderSpan.word32 mk.frame
    intro r hr
    apply keepAt
    right
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.reduceToNat]
    omega
  have objEq : ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 8) =
      ramReadU32 (t k).cpu.external (Transport.openFileAddr link o.val + 8) := by
    apply LoaderSpan.word32 mk.frame
    intro r hr
    apply keepAt
    right
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.reduceToNat]
    omega
  have numL : (ramReadU16 (t l).cpu.external (Transport.fdAddr link q f)).toNat = o.val + 1 := by
    rw [numEq]; exact num
  exact ⟨pp,write,idx,FsRun.boot_after boot le (keep _ boot),o,oi,
    ⟨numL,rt.balanced.holds q f o numL⟩,kindEq.trans kind,by rw [objEq]; exact obj⟩

end Kernel.Proofs.Direct.ProcessDescriptors
