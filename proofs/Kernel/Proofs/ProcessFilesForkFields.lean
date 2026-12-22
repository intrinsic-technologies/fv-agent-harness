import Kernel.Proofs.ProcessFilesMarked
import Kernel.Proofs.ProcessRunTailEffects

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open SlotModel.ProcessRun (cwd contextRam tailRam context_frame cwd_frame filesRam
  context_cwd files_bound published_frame tail_entries)
open Direct.FsRecovery (Bounded inherited)
open Direct.FsRecovery.Fork (output_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {p c : Fin 16} {x y : PlatformState}

def OpenFields (q : Addr) : Prop :=
  ∃ o : Description, Window (0x211d60 + 24 * o.val + 4) 8 q

theorem OpenFields.table {q : Addr} (hq : OpenFields q) : FsRun.TableBytes q := by
  obtain ⟨o,h⟩ := hq
  exact .inr (.inr (.inl ⟨o,by unfold Window at h ⊢; omega⟩))

theorem openFieldsAt (fr : Frame OpenFields m n) (o : Description) :
    ∀ k ∈ ([4,8] : List Addr), ramReadU32 n (Transport.openFileAddr link o.val + k) =
      ramReadU32 m (Transport.openFileAddr link o.val + k) := by
  have base : (Transport.openFileAddr link o.val).toNat = 0x211d60 + 24*o.val :=
    Direct.FsRecovery.reference_nat o.isLt
  intro k hk
  apply LoaderSpan.word32 fr
  intro a ha
  refine ⟨o,?_⟩
  unfold Window
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · have start : (Transport.openFileAddr link o.val + 4).toNat =
        (Transport.openFileAddr link o.val).toNat + 4 := addr_sum _ 4 (by omega)
    rw [addr_sum _ a (by omega),start]
    omega
  · have start : (Transport.openFileAddr link o.val + 8).toNat =
        (Transport.openFileAddr link o.val).toNat + 8 := addr_sum _ 8 (by omega)
    rw [addr_sum _ a (by omega),start]
    omega

theorem tail_openFields (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) : Frame OpenFields m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
    (Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
      (Frame.trans ((output_frame diff (files_bound c small bound) bp).mono ?_)
        ((published_frame _ c).mono ?_)))
  · rintro q ⟨o,h⟩
    unfold Window at h
    unfold SlotModel.ProcessRun.outsideContext Window
    constructor <;> omega
  · rintro q ⟨o,h⟩
    unfold Window at h
    unfold SlotModel.ProcessRun.outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · rintro q ⟨o,h⟩
    unfold Window at h
    refine ⟨⟨.inr (by omega),?_⟩,.inl (by omega)⟩
    intro j hj
    by_cases eq : j = o.val <;> omega
  · rintro q ⟨o,h⟩
    unfold Window at *
    omega

theorem forkCopies (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (initial : Frame FsRun.TableBytes x.cpu.external m)
    (final : Frame FsRun.TableBytes (tailRam m bp p c) y.cpu.external)
    (copy : Copyable x.cpu.external) (bal : FsRun.Balanced y.cpu.external) :
    Copyable y.cpu.external ∧ ∀ fd o u, File x p fd o u → File y c fd o u := by
  have fr := (initial.mono fun _ hp => OpenFields.table hp).trans
    ((tail_openFields diff small bound bp).trans (final.mono fun _ hp => OpenFields.table hp))
  have slots (i : Fin 16) (d : Fin 32) :
      FsRecovery.entry y.cpu.external i d = if i = c then inherited (FsRecovery.entry x.cpu.external p d)
        else FsRecovery.entry x.cpu.external i d := by
    have old (i : Fin 16) : FsRecovery.entry m i d = FsRecovery.entry x.cpu.external i d :=
      initial.load (FsRun.TableBytes.fd i d)
    have new : FsRecovery.entry y.cpu.external i d = FsRecovery.entry (tailRam m bp p c) i d :=
      final.load (FsRun.TableBytes.fd i d)
    rw [new,tail_entries diff small bound,old,old]
  refine ⟨copy.fork slots (fun o => openFieldsAt fr o 4 (by decide)),?_⟩
  exact fun _ _ _ held => copy.child bal (fun d => (slots c d).trans (ite_eq_left rfl)) (openFieldsAt fr) held

end Kernel.Proofs.Direct.ProcessFiles
