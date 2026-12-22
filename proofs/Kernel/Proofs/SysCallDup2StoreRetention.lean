import Kernel.Proofs.SysCallDup2Retains

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (number fd_low)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Retains Survivors ObjectArea PutEffect Room)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file slot_nat flag_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {m r : Ram} {p : Fin 16} {d : Addr}

theorem put_outside (small : d.toNat < 32) (m : Ram) (a : BitVec 16) (b : BitVec 8) :
    Frame (fun q => ¬ Window (slotAddr (procAddr p) d).toNat 3 q) m (Fcntl.put m p d a b) := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  unfold Fcntl.put
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by omega) ?_) (by omega) ?_
  all_goals intro q hq lo up; unfold Window at hq; omega

theorem put_objects (small : d.toNat < 32) (m : Ram) (a : BitVec 16) (b : BitVec 8) :
    Frame ObjectArea m (Fcntl.put m p d a b) := by
  have addr := slot_nat p small
  have hp := p.isLt
  exact (put_outside small m a b).mono fun q hq w => by unfold ObjectArea at hq; unfold Window at w; omega

theorem put_other (small : d.toNat < 32) (m : Ram) (a : BitVec 16) (b : BitVec 8)
    (q : Fin 16) (f : Fin 32) (ne : (q,f) ≠ (p,⟨d.toNat,small⟩)) :
    ramReadU16 (Fcntl.put m p d a b) (fdAddr lm q f) = ramReadU16 m (fdAddr lm q f) ∧
    ramReadU32 (Fcntl.put m p d a b) (fdAddr lm q f) = ramReadU32 m (fdAddr lm q f) := by
  have addr := slot_nat p small
  have hp := p.isLt
  have hq := q.isLt
  have hf := f.isLt
  refine slot_same (put_outside small m a b) q f fun k hk w => ?_
  unfold Window at w
  rw [slot_low q f k hk] at w
  apply ne
  have : q.val = p.val ∧ f.val = d.toNat := by omega
  rw [Prod.mk.injEq]
  exact ⟨Fin.ext this.1,Fin.ext this.2⟩

theorem put_zero (small : d.toNat < 32) (m : Ram) (b : BitVec 8) :
    number (Fcntl.put m p d 0 b) p ⟨d.toNat,small⟩ = 0 := by
  unfold number
  rw [slot_u16 _ p small]
  have addr := slot_nat p small
  have flag := flag_nat p small
  unfold file Fcntl.put
  rw [read_past]
  · rw [Kernel.Proofs.KernelObjects.Ramfs.memLoad_memStore_same16]; rfl
  · unfold Separate; omega

theorem clear_retains (small : d.toNat < 32) (m : Ram) :
    Retains m (Fcntl.put m p d 0 0) := by
  refine ⟨?_,Survivors.of_frame (put_objects small m 0 0)⟩
  intro q f nz
  by_cases e : (q,f) = (p,⟨d.toNat,small⟩)
  · rw [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact absurd (put_zero small m 0) nz
  · exact put_other small m 0 0 q f e

theorem install_retains (small : d.toNat < 32) (m : Ram) (a : BitVec 16) (b : BitVec 8) :
    RetainsExcept p ⟨d.toNat,small⟩ m (Fcntl.put m p d a b) :=
  ⟨fun q f ne _ => put_other small m a b q f ne,Survivors.of_frame (put_objects small m a b)⟩

theorem Retains.of_high (fr : Frame (fun a => a.toNat < 0x629300) m r) : Retains m r :=
  Retains.of_frame (fr.mono fun a ha => by
    have := Kernel.Proofs.Direct.FsRun.TableBytes.records ha
    unfold Kernel.Proofs.Direct.FsRun.Records at this
    omega)

theorem putEffect_retains {s bp bx : Addr} {j : Fin 128} {words : Nat}
    (h : PutEffect m s bp bx j words r) (st : Room s 40) : Retains m r :=
  Retains.of_low (h.low st) fun _ live => h.survivor st live

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
