import Harness.Proofs.ProcessTransportRecvTimer

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t root a b u : X86.State σ} {n k : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}
    {env : Secure.Environment σ} {value : Clock.Reading}

theorem Loop.tick [StackModel σ] [Separate σ] (h : Loop root s 0xe39 vs)
    (reach : Reach cfg z) (net : NetworkAt s cfg z p)
    (c : CertClockCall s t a 0xe3e) (edge : env.syscall a b) (reply : Clock.Response a b value) :
    ∃ u, CertWalk b u ∧ NetworkAt u cfg z p ∧
      memLoad u.external Global.state 32 = memLoad s.external Global.state 32 ∧
      gpr u 3 = gpr s 3 ∧ Output root s u ∧
      ((Loop root u 0xe06 vs ∧ value.ns.toNat < (gpr s 12).toNat) ∨
        (Loop root u 0xeda vs ∧ (gpr s 12).toNat ≤ value.ns.toNat)) := by
  obtain ⟨v,back⟩ := c.resume h.frame edge reply
  have next := h.move back.frame back.sp back.delta
    (back.saved 13 (by decide)) (back.saved 14 (by decide)) (back.saved 15 (by decide))
  have nv := net.above reach back.delta (Nat.le_trans (by decide) c.room)
  have same := SameTransport.above back.delta (Nat.le_trans (by decide) c.room)
  obtain ⟨w,path,g⟩ := afterClock (Bio.atFrame back.frame)
  rw [back.answer,back.saved 12 (by decide)] at path
  have sp : stackPtr w = stackPtr v := congrFun g 4
  have keep : Keep v w [0,3] := fun i _ => congrFun g i
  have state : memLoad w.external Global.state 32 = memLoad s.external Global.state 32 := by
    rw [path.mem]
    exact same.load _ _ (by decide)
  have bx := (congrFun g 3).trans (back.saved 3 (by decide))
  have nw := nv.same reach path.mem
  have d := h.depth
  have writes : Output root s w :=
    (Writes.stack back.delta (by omega) (by omega)).join (.same path.mem)
  split at path
  · rename_i early
    have run := next.readOnly (Bio.afterFrame back.frame path sp) path.mem keep
    exact ⟨w,back.cert.join path.walk,nw,state,bx,writes,.inl ⟨run,early⟩⟩
  · rename_i late
    have run := next.readOnly (Bio.afterFrame back.frame path sp) path.mem keep
    obtain ⟨u,wu,out,nu,state',bx',more⟩ := run.timeout reach nw
    exact ⟨u,back.cert.join (path.walk.join wu),nu,state'.trans state,bx'.trans bx,writes.join more,
      .inr ⟨out,Nat.le_of_not_lt late⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
