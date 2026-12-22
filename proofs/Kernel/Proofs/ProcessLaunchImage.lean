import Kernel.Proofs.ProcessLaunchSegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.PageTable
open ProcRecovery UserMap RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {i : Fin 16} {m : Ram} {b : ByteArray} {x y z t : View}
  {w : InitialWorld} {r : Role}

def LastBytes (m : Ram) (i : Fin 16) (b : ByteArray) : Prop :=
  ∀ n < elfPhCount b, ∀ va : Addr, ProcessView.covers (parsePhdr b n) va.toNat →
    (∀ j, n < j → j < elfPhCount b → ¬ ProcessView.covers (parsePhdr b j) va.toNat) →
    let h := parsePhdr b n
    let off := va.toNat - h.pVaddr
    peek m (Load.physical i va) =
      some (if off < h.pFilesz then baByte b (h.pOffset + off) else 0)

theorem installed (h : RetainedElf w r x y) : SlotInit.Installed r.slot y.ram := by
  obtain ⟨_,ready⟩ := h.ready
  obtain ⟨_,_,call⟩ := ready.calls
  exact call.installed

theorem roleLoaded (h : RetainedElf w r x y) (headers : Headers y.ram 0x123ff50 (r.bytes w))
    (out : Load.BootPost r.slot 0x123fef0 0x123ff50 y z)
    (post : Load.AfterStack w r x z t) (bytes : LastBytes z.ram r.slot (r.bytes w)) :
    ProcessView.Loaded t.ram r.slot (r.bytes w) := by
  obtain ⟨_,ready⟩ := h.ready
  intro n hn v cover last
  have bounds := limits headers.valid hn cover
  let va := BitVec.ofNat 64 v
  have nv : va.toNat = v := addr_nat (by omega)
  have c : ProcessView.covers (parsePhdr (r.bytes w) n) va.toNat := by rw [nv]; exact cover
  have row := (headers.contains hn va).mpr c
  have mapped := (out.segment ready.caller (by rw [headers.count]; exact hn) row).2
  have b := bytes n hn va c (by rw [nv]; exact last)
  have final := post.kept.mappedByte post.tree (by rw [nv]; exact bounds.1)
    (by rw [nv]; exact bounds.2) mapped b
  rw [nv] at final
  exact final

end Kernel.Proofs.Direct.ProcessLaunch
