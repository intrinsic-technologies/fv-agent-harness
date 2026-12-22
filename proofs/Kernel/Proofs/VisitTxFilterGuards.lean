import Kernel.Proofs.VisitTxFilterChecksum
import Kernel.Proofs.VisitTxFilterOffset

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {cfg : FilterConfig} {f : ByteArray} {root x : View} {k : Nat}

def guardCost (cfg : FilterConfig) (f : ByteArray) (k : Nat) :=
  ipCheckCost f + if ipv4HeaderChecksumValid f = true then
    3 + if 5 ≤ offWords f then
      5 + if 4 * offWords f ≤ tcpSize f then
        5 + if loadBe16 f 36 = cfg.providerPort then k else 3
      else 4
    else 4
  else 4

def TcpStart (w : InitialWorld) (cfg : FilterConfig) (f : ByteArray) (root : View) (k : Nat) :=
  ∀ y, Header cfg f → Stacked root y → y.pc = 0x2066fb → Live f y → y.regs[6] = buf →
    y.regs[11] = bump (tcpSize f) →
    (tcpChecksumValid f (tcpSize f) = true → allowedEgressFrame cfg f = true) →
    Run w k y (Result cfg f root)

theorem guards (s : Start cfg f root) (tail : TcpStart w cfg f root k) :
    Continue w cfg f root (guardCost cfg f k) := by
  intro x hdr h ip zero live
  unfold guardCost
  refine checkPc (ipCheck s h ip zero live) ?_ ?no
  case no => exact fun _ pc t => lateReject s t.1 pc
  rintro a pa ⟨sa,la,si,di⟩ valid
  have arg : Arguments f a := ⟨sa.packet s,s.arg.lo,si,di⟩
  refine checkPc (minOffset pa arg) ?_ ?no
  case no =>
    rintro b pb ⟨_,kb,mb⟩
    exact lateReject s (sa.step kb mb (by decide) (by decide)) pb
  rintro b pb ⟨ax,kb,mb⟩ min
  have sb := sa.step kb mb (by decide) (by decide)
  have lb := la.step kb (by decide)
  refine checkPc (fitsOffset pb hdr.min ax lb.cx) ?_ ?no
  case no =>
    rintro c pc ⟨_,kc,mc⟩
    exact lateReject s (sb.step kc mc (by decide) (by decide)) pc
  rintro c pc ⟨size,kc,mc⟩ fit
  have sc := sb.step kc mc (by decide) (by decide)
  have lc := lb.step kc (by decide)
  have arg' : Arguments f c :=
    ⟨sc.packet s,s.arg.lo,(kc 6 (by decide) (by decide)).trans
      ((kb 6 (by decide) (by decide)).trans si),(kc 7 (by decide) (by decide)).trans
      ((kb 7 (by decide) (by decide)).trans di)⟩
  refine checkPc (portTest pc arg' (sc.settings s)) ?_ ?_
  · rintro d pd ⟨_,kd,md⟩ port
    exact tail d hdr (sc.step kd md (by decide) (by decide)) pd (lc.step kd (by decide))
      ((kd 6 (by decide) (by decide)).trans arg'.si) ((kd 11 (by decide) (by decide)).trans size)
      (hdr.accepted s valid min fit port)
  · rintro d pd ⟨z,kd,md⟩
    exact restore s (sc.step kd md (by decide) (by decide)) pd fun bad => (bad z).elim

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
