import Kernel.Proofs.FsRecoverySysClose

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words nk : Nat} {x y z : View}

variable {w : Kernel.Spec.World.InitialWorld}

theorem Exit.frame (h : Exit x i s dest words y) (st : Room s 56) :
    Frame (Close.Fixed i s 56) x.ram y.ram := by
  have e := h.effect
  split at e
  · exact e.frame st
  · rw [e]; exact .refl _

theorem Exit.stack (h : Exit x i s dest words y) (st : Room s 56) :
    Frame (fun p => s.toNat ≤ p.toNat) x.ram y.ram :=
  (h.frame st).mono fun _ ha => fixed_high st ha

theorem Exit.proc (h : Exit x i s dest words y) (st : Room s 56) :
    Frame (fun a => ∃ q : Fin 16, Window (0x20d210 + 912*q.val) 776 a) x.ram y.ram := by
  apply (h.frame st).mono
  rintro a ⟨q,ha⟩
  unfold Window at ha
  exact fixed_low st (by unfold OutsideTable; omega) (by omega)

theorem Exit.runtime (h : Exit x i s dest poolWords y) (st : Room s 56)
    (rt : RuntimeTables w x.ram) : RuntimeTables w y.ram := by
  have e := h.effect
  split at e
  · exact e.runtime st rt
  · rw [e]; exact rt

theorem Exit.survivors (h : Exit x i s dest words y) (st : Room s 56) :
    Survivors x.ram y.ram := by
  have e := h.effect
  split at e
  · exact e.survivors st
  · rw [e]; exact .refl _

theorem Exit.retained (h : Exit x i s dest words y) (st : Room s 56)
    (live : (ramReadU16 y.ram (fdAddr lm q f)).toNat ≠ 0) :
    ramReadU16 y.ram (fdAddr lm q f) = ramReadU16 x.ram (fdAddr lm q f) ∧
    ramReadU32 y.ram (fdAddr lm q f) = ramReadU32 x.ram (fdAddr lm q f) := by
  have e := h.effect
  split at e
  · apply same_entry
    apply e.other st
    by_cases a : q = i
    · subst q
      exact .inr (fun eq => live (eq.symm ▸ (e.cleared st).1))
    · exact .inl a
  · rw [e]; exact ⟨rfl,rfl⟩

theorem Exit.successful (h : Exit x i s dest words y) (ok : y.regs[0] = 0) :
    x.regs[6] = BitVec.ofNat 64 (index x).val ∧
      Effect x.ram i (index x) s x.regs[5] x.regs[3] words y.ram := by
  have yes := h.ax.symm.trans ok
  have e := h.effect
  rw [ite_eq_left yes] at e
  exact ⟨(success yes).1,e⟩

theorem Exit.error (h : Exit x i s dest words y) (bad : y.regs[0] ≠ 0) :
    y.regs[0] = -9 ∧ y.ram = x.ram := by
  have no : result x i ≠ 0 := fun eq => bad (h.ax.trans eq)
  have e := h.effect
  rw [ite_eq_right no] at e
  exact ⟨h.ax.trans (failed no),e⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
