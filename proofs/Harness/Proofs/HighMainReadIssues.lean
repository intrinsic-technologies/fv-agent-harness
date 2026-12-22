import Harness.Proofs.HighMainReadProtectedSpec
import Harness.Proofs.HighMainCertSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem issueRead (request : PortRequest)
    {p : Code.Port} {s a : Slot.CPU} {xs : Bytes} (read : p.fd = 0)
    (buf : Code.Prefix p s xs) (here : At a p.site) (arg : Code.Port.Args p s a)
    (area : Slot.Area (p.base s) (p.limit s).toNat) (safe : p.Safe s)
    (low : 0x100de7db0 ≤ (p.base s).toNat) :
    HighSys.Request p a ∧ ServiceTrace.Destinations a := by
  have req := request here arg buf.small area (fun _ =>
    Nat.le_trans (by decide : Launch.Machine.textEnd ≤ 0x100de7db0) low)
  have nr := arg.syscall.trans read
  refine ⟨req,fun _ => ?_,?_,?_⟩
  · have cap : p.want s ≤ 4096 := Nat.min_le_right _ _
    have left : p.want s ≤ (p.limit s).toNat - p.used s := Nat.min_le_left _ _
    have part : Code.apart (gpr a 6) (gpr a 2).toNat := by
      rw [arg.address,arg.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact Code.apart.slice safe buf.small left
    have addr := Window.advanced area.span (Nat.le_of_lt buf.small)
    rw [←arg.address] at addr
    exact ⟨req.span,part,by omega,.inr (by omega)⟩
  · intro bad
    rw [nr] at bad
    exact ((by decide : (0 : BitVec 64) ≠ 32) bad).elim
  · intro bad
    rw [nr] at bad
    exact ((by decide : ¬ ((0 : BitVec 64) = 33 ∨ (0 : BitVec 64) = 35)) bad).elim

theorem readIssues (request : PortRequest) : ReadIssues := by
  constructor
  · intro root s a key loop xs h buf here arg
    have addr : (Code.Port.requestHead.base s).toNat = (X86Proofs.stackPtr s).toNat + 34 :=
      h.ctx.base.header
    have stack := h.ctx.stack
    refine issueRead request (p := .requestHead) rfl buf here arg ?_ h.ctx.base.readSafe (by omega)
    right
    change 0x103ef0000 ≤ (Code.Port.requestHead.base s).toNat ∧
      (Code.Port.requestHead.base s).toNat + 5 ≤ 0x103ff0000
    omega
  · intro root s a key loop n xs h buf here arg
    have addr : (Code.Port.requestData.base s).toNat = 0x100de7db0 := by
      change (gpr s 15).toNat = _
      rw [h.query]
      rfl
    have size : (Code.Port.requestData.limit s).toNat = n := h.len
    have maxSize := h.range.2
    refine issueRead request (p := .requestData) rfl buf here arg ?_ h.safe (Nat.le_of_eq addr.symm)
    left
    rw [addr,size]
    omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
