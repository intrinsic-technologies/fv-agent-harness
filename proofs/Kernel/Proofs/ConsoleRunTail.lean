import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunText

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x : View} {mac : MacAddr} {up : Bool} {count : Nat}

structure Tail (up : Bool) (count : Nat) (x y : View) : Prop where
  pc : y.pc = 0x20a3e9
  stack : Working y
  lens : Tx.Lengths (204+(ending up).length) y.regs
  piece : Piece 168 (lastText Kernel.Proofs.selectedDestination up count) x.ram y.ram

theorem completeTail (ip : x.pc = 0x20a2c5) (ptr : x.regs[14] = Tx.atByte 168)
    (off : x.regs[15] = 0x123fd19 - Tx.atByte 166)
    (work : Working x) (im : Immutable x.ram) (data : Fields mac up count x.ram) :
    NicExec.GuardCert (335 + ((if up then 317 else 56) + 93)) x (Tail up count x) := by
  have pair : NicExec.GuardCert (189+146) x
      (Numeric 0x20a39d 168 (Tx.atByte 203) 0xffffffffffffff25 (peerText Kernel.Proofs.selectedDestination ++ commandsText count) x) := by
    apply (peerField im ip ptr off work).bind (m := 146)
    intro a h
    have cur := data.frame (h.piece.protectedFrame.mono fieldsProtected)
    apply (commandsField h.ip h.cursor h.remaining h.work (h.piece.code im) cur.commands).weaken
    intro b out
    exact ⟨out.ip,out.cursor,out.remaining,out.work,
      h.piece.append out.piece (by rw [peerLength])⟩
  apply pair.bind (m := (if up then 317 else 56) + 93)
  intro a h
  have cur := data.frame (h.piece.protectedFrame.mono fieldsProtected)
  apply (finish h.ip h.cursor h.remaining cur.flag h.work (h.piece.code im)).weaken
  intro b out
  exact ⟨out.pc,out.stack,out.lens,h.piece.append out.piece
    (by rw [List.length_append,peerLength,commandsLength])⟩

end Kernel.Proofs.Direct.Console.Report
