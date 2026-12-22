import Kernel.Proofs.VisitTxFilterGuards
import Kernel.Proofs.VisitTxFilterTcpTail

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def tcpSum (f : ByteArray) := csumAddBytes (seed f) f 34 (tcpSize f)

def tcpCost (f : ByteArray) :=
  15 + (4 + (9 * (tcpSize f / 2) + (tailCost (tcpSize f) + (foldCost (tcpSum f).toBitVec + 7))))

theorem runTcp {w : InitialWorld} {cfg : FilterConfig} {root : View} {f : ByteArray}
    (s : Start cfg f root) : TcpStart w cfg f root (tcpCost f) := by
  intro x hdr stack ip live si len allowed
  obtain ⟨lo,size,hi⟩ := tcpRange s hdr
  unfold tcpCost
  refine (seedRun (w := w) s hdr stack ip live si len).bind ?_
  rintro a ⟨pa,va,sa,sia,la⟩
  refine (enterPairs (w := w) pa la lo hi).bind ?_
  rintro b ⟨pb,ib,lb,kb,mb⟩
  have sb := sa.step kb mb (by decide) (by decide)
  have sib := (kb 6 (by decide) (by decide)).trans sia
  have vb : b.regs[1].setWidth 32 = (seed f).toBitVec := by rw [kb 1 (by decide) (by decide),va]
  refine (tcpLoop (w := w) (i := 0) (k := tcpSize f / 2) (sb.packet s) size sib
    pb ib lb vb (Nat.zero_add _)).bind ?_
  rintro c ⟨pc,ic,vc,kc,mc⟩
  have sc := sb.step kc mc (by decide) (by decide)
  have sic := (kc 6 (by decide) (by decide)).trans sib
  have lc := (kc 11 (by decide) (by decide)).trans ((kb 11 (by decide) (by decide)).trans la)
  refine (tcpTail (w := w) (u := seed f) (sc.packet s) size sic pc ic lc vc).bind ?_
  rintro d ⟨pd,vd,kd,md⟩
  refine finishChecksum (u := tcpSum f) s (sc.step kd md (by decide) (by decide)) pd vd ?_
  intro valid
  apply allowed
  change (csumFold (tcpSum f) == 0) = true
  exact beq_iff_eq.mpr valid

theorem runBody {w : InitialWorld} {cfg : FilterConfig} {x : View} {f : ByteArray}
    (pc : x.pc = 0x2065b7) (arg : Arguments f x)
    (dx : x.regs[2].toNat = f.size) (bx : x.regs[3].toNat = f.size)
    (settings : Settings x.ram cfg) (mac : addresses cfg f = true)
    (sp : x.regs[4] = 0x123fef8) (ret : memLoad x.ram 0x123fef8 64 = 0x209523) :
    ∃ n, Run w n x (fun y => EgressRun.Filtered cfg f y ∧ y.regs[4] = 0x123ff00 ∧
      y.regs[3] = x.regs[3] ∧ y.regs[15] = x.regs[15] ∧
      Frame (fun p => ¬ Window 0x123fee8 16 p) x.ram y.ram) := by
  have s : Start cfg f x := ⟨arg,dx,bx,settings,mac,sp,ret⟩
  exact ⟨_,runHeader s pc (guards s (runTcp s))⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
