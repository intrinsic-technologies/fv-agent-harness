import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunAssemble
import Kernel.Proofs.PortCodecHex

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x : View} {mac : MacAddr} {hv up : Bool} {count : Nat}

def prefixBytes (mac : MacAddr) (hv up : Bool) : List UInt8 :=
  ([hvDigit hv] ++ platform) ++ (Hex.hexMac (if up then mac else zeroMac)).toUTF8.data.toList

omit [Kernel.Proofs.NetworkConfig] in
theorem prefixLength (mac : MacAddr) (hv up : Bool) : (prefixBytes mac hv up).length = 127 := by
  rw [prefixBytes,List.length_append,Hex.mac_length]
  rfl

structure Address (mac : MacAddr) (hv up : Bool) (x y : View) : Prop where
  pc : y.pc = 0x20a205
  ptr : y.regs[14] = Tx.atByte 143
  work : Working y
  piece : Piece 16 (prefixBytes mac hv up) x.ram y.ram

theorem addressField (ip : x.pc = 0x20a162) (ax : x.regs[0] = if hv then 1 else 0)
    (work : Working x) (im : Immutable x.ram) (data : Fields mac up count x.ram) :
    NicExec.GuardCert 802 x (Address mac hv up x) := by
  apply (platformPart ip ax work.sp work.bp im).bind (m := 211)
  intro a h
  have wa : Working a := ⟨h.sp,(h.keep 5 (by decide) (by decide)).trans work.bp,
    (h.keep 3 (by decide) (by decide)).trans work.bx⟩
  have current := data.frame (h.piece.protectedFrame.mono fieldsProtected)
  apply (select h.pc wa.bp current.flag).bind (m := 204)
  intro b choice
  have wb : Working b := wa.keep choice.keep (by decide) (by decide) (by decide)
  apply (Hex.firstMac (mac := mac) choice.pc choice.ptr choice.ax choice.dx
    (by rw [choice.ram]; exact current.source)).weaken
  intro c device
  have part : Piece 131 (Hex.hexMac (if up then mac else zeroMac)).toUTF8.data.toList
      a.ram c.ram := choice.ram ▸ device.piece
  exact ⟨device.pc,device.ptr,wb.keep device.keep (by decide) (by decide) (by decide),
    h.piece.append part rfl⟩

theorem firstFields (ip : x.pc = 0x20a162) (ax : x.regs[0] = if hv then 1 else 0)
    (work : Working x) (im : Immutable x.ram) (data : Fields mac up count x.ram) :
    NicExec.GuardCert 1171 x
      (Numeric 0x20a2c5 16 (Tx.atByte 168) (0x123fd19 - Tx.atByte 166)
        (firstText Kernel.Proofs.selectedDestination mac hv up) x) := by
  apply (addressField ip ax work im data).bind (m := 369)
  intro a first
  apply (localField first.pc first.ptr first.work (first.piece.code im)).bind (m := 216)
  intro b localOut
  have src : Hex.RouterSource Kernel.Proofs.selectedDestination.router b.ram := by
    have code := localOut.piece.code (first.piece.code im)
    intro j hj
    have addr : inRO (0x20c3c0 + bump j) :=
      (show Inside inRO 0x20c3c0 6 by simp [Inside,inRO]; intros; omega).byte j hj
    exact (code _ (.inr addr)).trans (congrArg some (routerByte ⟨j,hj⟩))
  apply (Hex.secondMac localOut.pc localOut.ptr localOut.ax localOut.dx src).weaken
  intro c router
  refine ⟨router.pc,router.ptr,router.count,
    localOut.work.keep router.keep (by decide) (by decide) (by decide),?_⟩
  have throughIp := first.piece.append localOut.piece (by rw [prefixLength])
  have allFields := throughIp.append router.piece
    (by rw [List.length_append,prefixLength,localLength])
  simpa only [prefixBytes,firstText,List.append_assoc] using allFields

theorem render (ip : x.pc = 0x20a162) (ax : x.regs[0] = if hv then 1 else 0)
    (work : Working x) (im : Immutable x.ram) (data : Fields mac up count x.ram)
    (buf : Tx.Buffer 0 banner x.ram) :
    NicExec.GuardCert (1171 + (335 + ((if up then 317 else 56) + 93))) x
      (Rendered mac hv up count x) := by
  apply (firstFields ip ax work im data).bind
  intro a first
  have current := data.frame (first.piece.protectedFrame.mono fieldsProtected)
  apply (completeTail first.ip first.cursor first.remaining first.work
    (first.piece.code im) current).weaken
  exact fun _ tail => rendered first.piece buf tail

end Kernel.Proofs.Direct.Console.Report
