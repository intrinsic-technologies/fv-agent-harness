import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.PrepCopyPipeBounds

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe

variable {m n : Ram} {w : InitialWorld}

theorem RuntimeTables.pipe_rows (h : RuntimeTables w m) {p : Fin 16}
    (rows : FixedRows p m n) (metadata : Frame Metadata m n)
    (keep : ∀ q, (peek m q).isSome → (peek n q).isSome)
    (bounds : (pipeHeader m p).used ≠ 0 →
      (PrepCopy.Pipe.head n p).toNat < 4096 ∧ (PrepCopy.Pipe.count n p).toNat ≤ 4096) :
    RuntimeTables w n ∧ SameChannels m n := by
  have tables := rows.tables h.files keep bounds
  exact ⟨⟨h.boot.tables metadata tables,h.dir.metadata metadata,tables,rows.balanced h.balanced,
    rows.ends h.ends⟩,rows.same⟩

theorem RuntimeTables.write_pipe (h : RuntimeTables w m) (p : Fin 16)
    (fr : Frame (fun q => Records q ∧ outsideWrite p q) m n)
    (keep : ∀ q, (peek m q).isSome → (peek n q).isSome)
    (bound : (PrepCopy.Pipe.count n p).toNat ≤ 4096) :
    RuntimeTables w n ∧ SameChannels m n := by
  have rows : FixedRows p m n := by
    apply fr.mono
    intro q hq
    unfold fixedByte tableByte Window at hq
    unfold Records outsideWrite Window
    rw [head_nat] at hq
    rw [data_nat,count_nat]
    omega
  have metadata : Frame Metadata m n := by
    apply fr.mono
    intro q hq
    unfold Metadata Window at hq
    unfold Records outsideWrite Window
    rw [data_nat,count_nat]
    omega
  have head : PrepCopy.Pipe.head n p = PrepCopy.Pipe.head m p := by
    refine fr.load (a := headAddr p) (n := 32) ?_
    unfold Inside Records outsideWrite Window
    rw [head_nat,data_nat,count_nat]
    exact ⟨by omega,by omega,by intro q lo hi; omega⟩
  refine h.pipe_rows rows metadata keep fun used => ⟨?_,bound⟩
  rw [head]
  have b := h.files.pipes p used
  rw [header_read] at b
  exact b.1

end Kernel.Proofs.Direct.FsRun
