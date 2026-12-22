import Harness.Proofs.HighMainReadSpec
import Harness.Proofs.HighMainCertSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem readStep (move : HighSys.Move) (request : PortRequest)
    {p : Code.Port} {s : Slot.CPU} {xs : Bytes}
    (buf : Code.Prefix p s xs) (ready : p.ready s)
    (area : Slot.Area (p.base s) (p.limit s).toNat)
    (low : 0x100de7db0 ≤ (p.base s).toNat) : ReadStep p s := by
  obtain ⟨a,pre,args,post⟩ := move buf.top ready buf.small
  have req := request pre.toAt args buf.small area (fun _ =>
    Nat.le_trans (by decide : Launch.Machine.textEnd ≤ 0x100de7db0) low)
  refine ⟨a,pre,req,args,?_⟩
  intro env b bs trap
  obtain ⟨u,after,result⟩ := post trap
  refine ⟨u,after,?_,result⟩
  intro x bound
  apply result.change.other x
  left
  rw [Window.advanced area.span (Nat.le_of_lt buf.small)]
  omega

theorem readHeaderStep (move : HighSys.Move) (request : PortRequest) : ReadHeader := by
  intro root s key loop xs h buf
  have addr : (Code.Port.requestHead.base s).toNat = (X86Proofs.stackPtr s).toNat + 34 :=
    h.ctx.base.header
  have stack := h.ctx.stack
  refine readStep move request buf True.intro ?_ (by omega)
  right
  change 0x103ef0000 ≤ (Code.Port.requestHead.base s).toNat ∧
    (Code.Port.requestHead.base s).toNat + 5 ≤ 0x103ff0000
  omega

theorem readBodyStep (move : HighSys.Move) (request : PortRequest) : ReadBody := by
  intro root s key loop n xs h buf
  have addr : (Code.Port.requestData.base s).toNat = 0x100de7db0 := by
    change (gpr s 15).toNat = _
    rw [h.query]
    rfl
  have size : (Code.Port.requestData.limit s).toNat = n := h.len
  have maxSize := h.range.2
  refine readStep move request buf h.cap ?_ (Nat.le_of_eq addr.symm)
  left
  rw [addr,size]
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
