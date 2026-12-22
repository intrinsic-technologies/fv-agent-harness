import Kernel.Proofs.ProcessChildrenFrame
import Kernel.Proofs.FsSyscallOpenChannels

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView
open FsRecovery (entry_number entry_flag kernel_flag_iff)
open SlotModel.FsRun.SysOpen (OpenChan OpenMade MadeKeep chanSame chanFd chanFile fdNat)
open FsRun (Balanced active_refs slot_read file_nat)
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem Copyable.openChan {m n : Ram} {p : Fin 16}
    (h : Copyable m) (bal : Balanced m) (made : OpenChan p m n)
    (clear : ∀ d j, OpenMade p d j m n →
      ¬ FsRun.marked (ramReadU32 n (Transport.fdAddr link p d))) : Copyable n := by
  rcases made with same | ⟨d,j,mk⟩
  · exact h.frame (chanSame same)
  intro q f o slot kind
  by_cases eq : q = p ∧ f = d
  · obtain ⟨rfl,rfl⟩ := eq
    rw [entry_flag]
    exact Classical.byContradiction fun bad => clear _ _ mk ((kernel_flag_iff _ _ _).mpr bad)
  have diff : q.val ≠ p.val ∨ f.val ≠ d.val := by
    by_cases a : q = p
    · exact .inr fun b => eq ⟨a,Fin.ext b⟩
    · exact .inl fun b => a (Fin.ext b)
  have word : FsRecovery.entry n q f = FsRecovery.entry m q f := by
    refine mk.frame.load (a := Transport.fdAddr FsRun.lm q f) (n := 32) ?_
    obtain ⟨lo,hi,inside⟩ := chanFd q f
    refine ⟨lo,hi,fun r hr hr' => ⟨inside r hr hr',?_,?_⟩⟩ <;>
      rw [fdNat q f] at hr hr' <;> unfold Window <;> omega
  rw [word] at slot ⊢
  have used := active_refs bal (i := q) (fd := f) (j := o)
    (by rw [slot_read,← entry_number]; exact slot)
  have distinct : o.val ≠ j.val := fun e => used (by rw [Fin.ext e]; exact mk.free)
  have row : Inside (MadeKeep p d j.val) (Transport.openFileAddr FsRun.lm o.val) 12 := by
    obtain ⟨lo,hi,inside⟩ := chanFile o
    refine ⟨lo,hi,fun r hr hr' => ⟨inside r hr hr',?_,?_⟩⟩ <;>
      rw [file_nat o.isLt] at hr hr' <;> unfold Window <;> omega
  have tag : ramReadU32 n (Transport.openFileAddr link o.val + 4) =
      ramReadU32 m (Transport.openFileAddr link o.val + 4) :=
    LoaderSpan.word32 mk.frame _ (row.sub 4 4 (by decide)).byte
  rw [tag] at kind
  exact h q f o slot kind

end Kernel.Proofs.Direct.ProcessFiles
