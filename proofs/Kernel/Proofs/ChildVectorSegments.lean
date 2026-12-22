import Kernel.Proofs.ChildDataSpec

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (BytesAt)
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev Iovec := BitVec 64 × BitVec 64

def encode (entry : Iovec) : List UInt8 :=
  (Elf.littleEndianBytes entry.1.toNat 8).data.toList ++
  (Elf.littleEndianBytes entry.2.toNat 8).data.toList

def doneBytes (pre : List Iovec) : Nat :=
  (pre.map fun pair => pair.2.toNat).sum

def Full (pre : List Iovec) : Prop :=
  ∀ pair ∈ pre, pair.2.toNat ≤ 4096

structure Table (x : PlatformState) (i : Fin 16) (entries : List Iovec) : Prop where
  count : entries.length = x.cpu.GPR[2].toNat
  small : entries.length ≤ 16
  copied : BytesAt x i x.cpu.GPR[6].toNat (entries.flatMap encode)

structure Segment (s : TraceStates) (row i : Fin 16) (j u t : Nat)
    (pre post : List Iovec) (x : View) : Prop where
  table : Table (s j) i (pre ++ (x.regs[2], x.regs[1]) :: post)
  full : Full pre
  count : ChildData.word s row t 16 = ChildData.word s row u 16 + doneBytes pre
  measured : ChildData.Measured s row j t i x

theorem doneBytes_step (pre : List Iovec) (pair : Iovec) :
    doneBytes (pre ++ [pair]) = doneBytes pre + pair.2.toNat := by
  simp [doneBytes, List.sum_append]

theorem Full.step {pre : List Iovec} {pair : Iovec} (old : Full pre)
    (small : pair.2.toNat ≤ 4096) : Full (pre ++ [pair]) := by
  intro e he
  rcases List.mem_append.mp he with prior | last
  · exact old e prior
  exact List.mem_singleton.mp last ▸ small

theorem Full.bound {pre : List Iovec} (full : Full pre) :
    doneBytes pre ≤ pre.length * 4096 := by
  induction pre with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have first := full a (by simp)
    have prev := ih fun e he => full e (List.mem_cons_of_mem _ he)
    rw [show doneBytes (a :: rest) = a.2.toNat + doneBytes rest by simp [doneBytes], List.length_cons]
    omega

end Kernel.Proofs.Direct.ChildVector
