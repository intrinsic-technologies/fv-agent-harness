import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunNetwork
import Kernel.Proofs.ConsoleRunMarker
import Kernel.Proofs.PortCodecHexFields

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {n i count : Nat} {pc ptr rem : Addr}
  {bytes : List UInt8} {cl : List Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Hex.Post.piece (h : Hex.Post pc i bytes ptr rem cl x y) :
    Report.Piece i bytes x.ram y.ram :=
  ⟨h.frame.mono fun _ hp => hp.2,h.buffer⟩

namespace Report

def localText (d : Destination) : List UInt8 :=
  [0x20] ++ (Hex.hexDigits d.localIp.toNat 8).toUTF8.data.toList ++ arrow

def peerText (d : Destination) : List UInt8 :=
  ([0x20] ++ (Hex.hexDigits d.peerIp.toNat 8).toUTF8.data.toList) ++
  ([0x3a] ++ (Hex.hexDigits d.peerPort.toNat 4).toUTF8.data.toList)

def commandsText (count : Nat) : List UInt8 :=
  submitted ++ (Hex.hexDigits count 2).toUTF8.data.toList

omit [Kernel.Proofs.NetworkConfig] in
theorem localLength (d : Destination) : (localText d).length = 13 := by
  rw [localText,List.length_append,List.length_append,Hex.digits_length]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem peerLength (d : Destination) : (peerText d).length = 14 := by
  simp only [peerText,List.length_append,Hex.digits_length]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem commandsLength (count : Nat) : (commandsText count).length = 22 := by
  rw [commandsText,List.length_append,Hex.digits_length]
  rfl

structure Router (x y : View) : Prop where
  pc : y.pc = 0x20a270
  ptr : y.regs[14] = Tx.atByte 156
  ax : y.regs[0] = 0x123fd19
  dx : y.regs[2] = 0
  work : Working y
  piece : Piece 143 (localText Kernel.Proofs.selectedDestination) x.ram y.ram

theorem localField (ip : x.pc = 0x20a205) (p : x.regs[14] = Tx.atByte 143)
    (work : Working x) (im : Immutable x.ram) : NicExec.GuardCert 153 x (Router x) := by
  apply (localArgs im ip p).bind (m := 148)
  intro a h
  have wa : Working a := work.keep h.keep (by decide) (by decide) (by decide)
  apply (Hex.localIp h.pcEq h.atPtr h.ax h.cx).bind (m := 36)
  intro b out
  have wb : Working b := wa.keep out.keep (by decide) (by decide) (by decide)
  have part := h.piece.append out.piece rfl
  apply (toRouter out.pc out.ptr wb.sp wb.bp (part.code im)).weaken
  rintro c ⟨arrowPost,ax,dx⟩
  refine ⟨arrowPost.ip,(arrowPost.keep 14 (by decide) (by decide)).trans out.ptr,ax,dx,
    arrowPost.working wb,part.append arrowPost.piece ?_⟩
  rw [List.length_append,Hex.digits_length]
  rfl

structure Numeric (pc : Addr) (idx : Nat) (ptr rem : Addr) (bytes : List UInt8)
    (x y : View) : Prop where
  ip : y.pc = pc
  cursor : y.regs[14] = ptr
  remaining : y.regs[15] = rem
  work : Working y
  piece : Piece idx bytes x.ram y.ram

theorem peerField (im : Immutable x.ram) (ip : x.pc = 0x20a2c5) (p : x.regs[14] = Tx.atByte 168)
    (off : x.regs[15] = 0x123fd19 - Tx.atByte 166) (work : Working x) :
    NicExec.GuardCert 189 x
      (Numeric 0x20a34d 168 (Tx.atByte 201) 0xffffffffffffff27 (peerText Kernel.Proofs.selectedDestination) x) := by
  apply (peerArgs im ip p).bind (m := 184)
  intro a h
  have wa : Working a := work.keep h.keep (by decide) (by decide) (by decide)
  apply (Hex.peerIp h.pcEq h.atPtr h.ax h.cx).bind (m := 64)
  intro b address
  have wb : Working b := wa.keep address.keep (by decide) (by decide) (by decide)
  apply (portArgs (address.piece.code (h.piece.code im)) address.pc address.ptr).bind (m := 60)
  intro c colon
  have wc : Working c := wb.keep colon.keep (by decide) (by decide) (by decide)
  apply (Hex.peerPort colon.pcEq colon.atPtr colon.ax colon.cx).weaken
  intro d port
  refine ⟨port.pc,port.ptr,?_,wc.keep port.keep (by decide) (by decide) (by decide),
    (h.piece.append address.piece rfl).append (colon.piece.append port.piece rfl) ?_⟩
  · rw [port.count,colon.keep 15 (by decide) (by decide),address.count,
      h.keep 15 (by decide) (by decide),off]
    rfl
  · rw [List.length_append,Hex.digits_length]
    rfl

theorem commandsField (ip : x.pc = 0x20a34d) (p : x.regs[14] = Tx.atByte 201)
    (off : x.regs[15] = 0xffffffffffffff27) (work : Working x) (im : Immutable x.ram)
    (cnt : (memLoad x.ram 0x62a9e0 16).toNat = count) :
    NicExec.GuardCert 146 x
      (Numeric 0x20a39d 182 (Tx.atByte 203) 0xffffffffffffff25 (commandsText count) x) := by
  apply (toCommands ip p work.sp im cnt).bind (m := 30)
  rintro a ⟨title,ax,cx⟩
  have wa := title.working work
  have next := (title.keep 14 (by decide) (by decide)).trans p
  apply (Hex.commands title.ip next ax cx).weaken
  intro b out
  refine ⟨out.pc,out.ptr,?_,wa.keep out.keep (by decide) (by decide) (by decide),
    title.piece.append out.piece rfl⟩
  rw [out.count,title.keep 15 (by decide) (by decide),off]
  rfl

end Report
end Kernel.Proofs.Direct.Console
