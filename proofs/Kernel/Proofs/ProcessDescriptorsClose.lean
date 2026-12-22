import Kernel.Proofs.FsRecoverySysCloseRetained
import Kernel.Proofs.FsRecoverySysCloseReply
import Kernel.Proofs.FsRunRecords

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (same_entry)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records TableBytes)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
local notation "lm" => KernelLinkMap.pinned

variable {i q : Fin 16} {f : Fin 32} {s dest : Addr} {words : Nat} {x y : View}

theorem Exit.othersRdi (h : Exit x i s dest words y) (st : Room s 56)
    (ne : q ≠ i ∨ f.val ≠ x.regs[6].toNat) :
    ramReadU32 y.ram (fdAddr lm q f) = ramReadU32 x.ram (fdAddr lm q f) := by
  have e := h.effect
  split at e
  next ok =>
    apply (same_entry (e.other st ?_)).2
    rcases ne with ne | ne
    · exact .inl ne
    · right
      intro eq
      apply ne
      have small : x.regs[6].toNat ≤ 31 := by
        apply Classical.byContradiction
        intro big
        unfold result at ok
        rw [ite_eq_left (by omega)] at ok
        exact absurd ok (by decide)
      rw [eq]
      show x.regs[6].toNat % 32 = x.regs[6].toNat
      omega
  next => rw [e]

open Kernel.Spec.World Kernel.Spec.Guarantees
variable {w : InitialWorld} {t : TraceStates} {k : Nat} {ip : Addr} {u : View} {c : PlatformState}

variable [Kernel.Proofs.NetworkConfig]

theorem Scheduled.others (h : Scheduled w t k i ip u c)
    (ne : q ≠ i ∨ f.val ≠ (regRdi (t k).cpu).toNat) :
    ramReadU32 c.cpu.external (fdAddr lm q f) = ramReadU32 u.ram (fdAddr lm q f) := by
  obtain ⟨y,x,v,z,fresh,handler,rsi,done,ram,mt,_⟩ := h.execution
  have before : Frame TableBytes u.ram x.ram :=
    (fresh.frame.mono fun _ hp => tables_outside hp i).trans
      ((handler_frame fresh handler).mono fun _ hp => TableBytes.records hp)
  have after : Frame TableBytes v.ram c.cpu.external := by
    apply Frame.trans (m' := z.ram)
    · rw [ram]; exact write_frame _ _ _
    · exact mt.mem.mono fun _ hp => Records.input (TableBytes.records hp)
  have mid := done.othersRdi room (q := q) (f := f) (by rw [rsi]; exact ne)
  exact ((TableBytes.channels after).fd q f).symm.trans
    (mid.trans ((TableBytes.channels before).fd q f).symm)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
