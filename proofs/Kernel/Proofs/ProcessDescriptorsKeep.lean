import Kernel.Proofs.ProcessChildrenFork
import Kernel.Proofs.ProcessDescriptorsPaths
import Kernel.Proofs.BlockFrameSurvive
import Kernel.Proofs.FsRecoverySysCloseChannels
import Kernel.Proofs.FsRecoverySysCloseRetains
import Kernel.Proofs.FsRunActive
import Kernel.Proofs.ProcessRunGetpid

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.World X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber openFile)
open Kernel.Proofs.Direct.FsRun (RuntimeTables number fileKind object)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Survivors file_fields active_used)

variable {a : KernelArtifact} {w : InitialWorld} {t : TraceStates} {k l : Nat}

theorem Fixed.retainedKeep (h : Fixed a t k)
    (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior t k l)
    (peers : ∀ q j, j ≤ k → j < l → BlockFrame.Guard t q j l → ∀ f,
      ramReadU32 (t l).cpu.external (Transport.fdAddr link q f) =
        ramReadU32 (t k).cpu.external (Transport.fdAddr link q f))
    (rt : RuntimeTables w (t l).cpu.external)
    (files : Survivors (t k).cpu.external (t l).cpu.external)
    (keep : ∀ p : Nat, p < 4 → ramReadU32 (t l).cpu.external (Transport.pipeAddr link p) = 1 →
      FsRun.KeepsPipe t k l p)
    (copy : ProcessFiles.Copyable (t l).cpu.external)
    (service : ServiceNoFile.Safe (t l).cpu.external)
    (slots : ∀ (q : Slot) (f : Fin 32), Transport.original link t l q →
      Transport.endpoint q.val f.val ≠ 0 →
      (∀ u, u < l → Call a t q u → ¬ Rebinds (t u) f.val) →
      ramReadU16 (t l).cpu.external (Transport.fdAddr link q f) =
        ramReadU16 (t k).cpu.external (Transport.fdAddr link q f)) :
    Fixed a t l := by
  refine ⟨?_,h.history.step le inside fun q j lo hi pending =>
    BlockFrame.Same.of_survivors le rt files
      (peers q j lo hi pending) keep,copy,service⟩
  intro q f orig nz hist
  obtain ⟨p,write,idx,boot,o,oi,⟨num,_⟩,kind,obj⟩ :=
    h.bound q f (original_prior orig seen le) nz (fun u lt c => hist u (by omega) c)
  have same := slots q f orig nz hist
  have numL : (ramReadU16 (t l).cpu.external (Transport.fdAddr link q f)).toNat = o.val + 1 := by
    rw [same]; exact num
  have slotL : slotNumber (t l).cpu.external q f = o.val + 1 := by
    rw [FsRun.slot_read]; exact numL
  have refsL := FsRun.active_refs rt.balanced slotL
  obtain ⟨_,kindEq,objEq⟩ := files o refsL
  obtain ⟨kk,ok⟩ := file_fields (t k).cpu.external o (idx := o.val+1) rfl
  obtain ⟨kl,ol⟩ := file_fields (t l).cpu.external o (idx := o.val+1) rfl
  have kindNat : fileKind (t l).cpu.external (o.val+1) = fileKind (t k).cpu.external (o.val+1) :=
    kl.symm.trans (kindEq.trans kk)
  have objNat : object (t l).cpu.external (o.val+1) = object (t k).cpu.external (o.val+1) :=
    ol.symm.trans (objEq.trans ok)
  unfold fileKind at kindNat
  unfold object at objNat
  rw [Nat.add_sub_cancel] at kindNat objNat
  have kindL : ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 4) =
      (if write then 4 else 3) :=
    (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq kindNat)).trans kind
  have objL : (ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 8)).toNat = p.val :=
    objNat.trans obj
  have nzL : number (t l).cpu.external q f ≠ 0 := by
    change (ramReadU16 (t l).cpu.external (Transport.fdAddr link q f)).toNat ≠ 0
    rw [numL]; omega
  have numEq : number (t l).cpu.external q f = o.val + 1 := numL
  have tag : fileKind (t l).cpu.external (number (t l).cpu.external q f) = 3 ∨
      fileKind (t l).cpu.external (number (t l).cpu.external q f) = 4 := by
    unfold fileKind
    rw [numEq,Nat.add_sub_cancel,kindL]
    cases write <;> simp
  have used := active_used rt nzL tag
  have objP : object (t l).cpu.external (number (t l).cpu.external q f) = p.val := by
    unfold object
    rw [numEq,Nat.add_sub_cancel]
    exact objL
  rw [objP] at used
  exact ⟨p,write,idx,FsRun.boot_after boot le (keep p.val p.isLt used),o,oi,⟨numL,rt.balanced.holds q f o numL⟩,kindL,objL⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem not_live_of_word {x : PlatformState} {v : Fin 16} {word : BitVec 32}
    (h : memLoad x.cpu.external (ProcessRun.fieldAddr v 688) 32 = word)
    (h1 : word ≠ 1) (h2 : word ≠ 2) : ¬ Transport.live link x v := by
  intro live
  have eq := ProcessRun.field_load x v (off := 688) (by decide)
  rw [h] at eq
  rcases live with l1 | l2
  · have e1 : Transport.procField link x v 688 = 1 := l1
    rw [e1] at eq
    exact h1 eq
  · have e2 : Transport.procField link x v 688 = 2 := l2
    rw [e2] at eq
    exact h2 eq

omit [Kernel.Proofs.NetworkConfig] in
theorem not_live_of_state {x : PlatformState} {v : Fin 16}
    (h : memLoad x.cpu.external (ProcessRun.fieldAddr v 688) 32 = 3) :
    ¬ Transport.live link x v :=
  not_live_of_word h (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem original_live {s : TraceStates} {r : Nat} {v : Fin 16}
    (h : Transport.original link s r v) : Transport.live link (s r) v := by
  obtain ⟨_,st,hst,_,hist⟩ := h
  exact (hist r hst (Nat.le_refl _)).1

theorem Fixed.fork (h : Fixed a t k) (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior t k l)
    (used : ∀ x, k ≤ x → x < l → ∀ q : Fin 4,
      ramReadU32 (t (x+1)).cpu.external (Transport.pipeAddr link q.val) =
        ramReadU32 (t x).cpu.external (Transport.pipeAddr link q.val))
    (rt : RuntimeTables w (t l).cpu.external) {c : Fin 16}
    (freeC : ¬ Transport.live link (t k) c) (big : 3 ≤ c.val)
    (others : ∀ (q : Fin 16) (fd : Fin 32), q ≠ c →
      ramReadU32 (t l).cpu.external (Transport.fdAddr link q fd) =
        ramReadU32 (t k).cpu.external (Transport.fdAddr link q fd))
    (files : ∀ n, n ≠ 0 → n ≤ 128 → fileKind (t l).cpu.external n = fileKind (t k).cpu.external n ∧
      object (t l).cpu.external n = object (t k).cpu.external n)
    {p : Fin 16} (copied : ∀ fd, number (t l).cpu.external c fd ≠ 0 →
      ramReadU32 (t l).cpu.external (Transport.fdAddr link c fd) =
        ramReadU32 (t k).cpu.external (Transport.fdAddr link p fd) ∧
      ¬ FsRun.marked (ramReadU32 (t k).cpu.external (Transport.fdAddr link p fd))) :
    Fixed a t l := by
  have keep (p : Nat) (boot : Transport.bootPipe link t k p) : FsRun.KeepsPipe t k l p := by
    obtain ⟨small,_,start,_,cont⟩ := boot
    have all : ∀ d, k + d ≤ l →
        ramReadU32 (t (k+d)).cpu.external (Transport.pipeAddr link p) = 1 := by
      intro d
      induction d with
      | zero => exact fun _ => cont k start (Nat.le_refl _)
      | succ d ih =>
        intro hd
        have u := used (k+d) (by omega) (by omega) ⟨p,small⟩
        rw [show k+(d+1) = (k+d)+1 by omega,u]
        exact ih (by omega)
    intro x lo hi
    have e := all (x-k) (by omega)
    rw [show k+(x-k) = x by omega] at e
    exact e
  have pending : BlockFrame.History t l := by
    apply h.history.step le inside
    intro q j lo _ old
    have ne : q ≠ c := fun eq => freeC (eq ▸ old.alive k lo le)
    exact BlockFrame.Same.of_keep le (fun f => others q f ne)
      (fun _ o _ => files (o.val+1) (by omega) (by omega)) keep
  refine ⟨?_,pending,h.copy.forkEntry others copied files,
    h.service.forkEntry big others files⟩
  intro q f orig nz hist
  have prior := original_prior orig seen le
  have ne : q ≠ c := fun eq => freeC (eq ▸ original_live prior)
  obtain ⟨p,write,idx,boot,o,oi,⟨num,_⟩,kind,obj⟩ :=
    h.bound q f prior nz (fun u lt cl => hist u (by omega) cl)
  have numL : (ramReadU16 (t l).cpu.external (Transport.fdAddr link q f)).toNat = o.val + 1 := by
    rw [FsRun.fd_low,others q f ne,← FsRun.fd_low]
    exact num
  obtain ⟨fk,fo⟩ := files (o.val+1) (by omega) (by omega)
  unfold fileKind at fk
  unfold object at fo
  rw [Nat.add_sub_cancel] at fk fo
  have kindL : ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 4) =
      (if write then 4 else 3) :=
    (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq fk)).trans kind
  have objL : (ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 8)).toNat = p.val :=
    fo.trans obj
  exact ⟨p,write,idx,FsRun.boot_after boot le (keep _ boot),o,oi,⟨numL,rt.balanced.holds q f o numL⟩,kindL,objL⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem low_of_word {u v : Ram} {q : Fin 16} {f : Fin 32}
    (h : ramReadU32 v (Transport.fdAddr link q f) = ramReadU32 u (Transport.fdAddr link q f)) :
    ramReadU16 v (Transport.fdAddr link q f) = ramReadU16 u (Transport.fdAddr link q f) := by
  rw [FsRun.fd_low,FsRun.fd_low,h]

end Kernel.Proofs.Direct.ProcessDescriptors
