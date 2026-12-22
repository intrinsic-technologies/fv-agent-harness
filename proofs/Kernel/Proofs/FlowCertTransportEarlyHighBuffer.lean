import Kernel.Proofs.FlowCertTransportEarlyHighTransfer

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open RoleLoader UserCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {r : Role} {i : Fin 16} {m : Ram} {va len q ret : Addr}
  {x t : View} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Local.Kernel.Proofs.Direct.RoleLoader.Journal.copy_to_stack (hw : valid w) (pages : StackPages i 256 m) (fit : OnStack va len)
    (src : ArgBuffer q len) :
    ∃ steps, ∀ {D J s ret x}, Bulk.Request m true i va len s ret x → x.regs[2] = q →
      Present x.ram → UserState.Tree x.ram i → UserRun.SlotBacked x.ram i →
      HighCert.Protects w J → (∀ a v, (c6iMetalLayout.slotRange i).contains a → J a v) →
      High.Guard w D (StackJournal i J) steps x (fun y =>
        Bulk.Success true i va q len s ret x y ∧ Present y.ram) := by
  have ne : len ≠ 0 := by
    intro eq
    have pos := fit.2.1
    rw [eq] at pos
    exact (Nat.lt_irrefl 0) pos
  obtain ⟨steps,run⟩ := High.Guard.guarded_success hw ne (pages.access fit)
  refine ⟨steps,?_⟩
  intro D J s ret x req arg pres tree back safe log
  have off : HighCert.OffKey w q len.toNat :=
    HighCert.OffKey.low hw (Nat.le_trans src.2 (by decide))
  have safeSrc : SlotModel.SysTransition.RxOut q :=
    SlotModel.SysTransition.rxOut_low (by have := src.2; omega)
  refine High.Guard.present (run (k := q) (q := q) req arg safeSrc
    (src.buffers pres tree back req.lo req.hi) off (StackJournal.protects (i := i) safe) ?_) pres
  intro a v written
  change HighCopy.RxLog x.ram i va q len.toNat a v at written
  exact StackJournal.of_rx tree fit log (q := q) written

kept_high Kernel.Proofs.Direct.RoleLoader.Journal.place_buffer
end Kernel.Proofs.Direct.NetRun.Early
