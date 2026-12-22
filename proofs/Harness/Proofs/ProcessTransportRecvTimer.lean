import Harness.Proofs.ProcessTransportRecvWrites
import Harness.Proofs.ProcessTransportRecvPoll
import Harness.Proofs.ProcessTransportCursorPeer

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

private theorem keepMac {x : Word} {bs : JobChannel.Bytes}
    (d : Binary.Change s t 0x10002e000 0x10002e008)
    (h : Resident s.external x bs) (base : 0x10002e008 ≤ x.toNat)
    (endAt : x.toNat + bs.length ≤ 2^64) : Resident t.external x bs := by
  apply h.kept (Nat.le_refl _)
  intro i lt
  apply d.other
  right
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem NetworkAt.netErr (h : NetworkAt s cfg z p) (reach : Reach cfg z)
    (d : Binary.Change s t 0x10002e000 0x10002e008) :
    NetworkAt t cfg z p ∧ memLoad t.external Global.state 32 = memLoad s.external Global.state 32 := by
  refine ⟨⟨h.sock.keep reach.tracked.valid.1 d (by decide),h.peer.keep d (by decide),
    ?_,h.access.keep d⟩,loadAcross d (by decide) (.inr (by decide))⟩
  exact ⟨keepMac d h.route.next (by decide) (by change (config+6).toNat + 6 ≤ _; decide),
    keepMac d h.route.nic (by decide) (by change config.toNat + 6 ≤ _; decide),
    (loadAcross (x := config+12) (bits := 32) d (by decide) (.inr (by decide))).trans h.route.src,
    (loadAcross (x := config+16) (bits := 32) d (by decide) (.inr (by decide))).trans h.route.dst,
    (loadAcross (x := config+20) (bits := 16) d (by decide) (.inr (by decide))).trans h.route.port⟩

theorem Loop.polledBranch (h : Loop root s 0xe31 vs) :
    ∃ t, CertWalk s t ∧ t.external = s.external ∧ gpr t = gpr s ∧
      (Loop root t 0xeda vs ∨ Loop root t 0xe39 vs) := by
  obtain ⟨t,path,g⟩ := afterPoll (Bio.atFrame h.frame)
  have sp : stackPtr t = stackPtr s := congrFun g 4
  have keep : Keep s t [0,3] := fun j _ => congrFun g j
  refine ⟨t,path.walk,path.mem,g,?_⟩
  split at path
  · exact .inl (h.readOnly (Bio.afterFrame h.frame path sp) path.mem keep)
  · exact .inr (h.readOnly (Bio.afterFrame h.frame path sp) path.mem keep)

theorem Loop.timer [StackModel σ] [Separate σ] (h : Loop root s 0xe39 vs) :
    ∃ t a, CertClockCall s t a 0xe3e := repeatedSample (n := 30) h.frame

theorem Loop.timeout [StackModel σ] [Separate σ] (h : Loop root s 0xe43 vs)
    (reach : Reach cfg z) (net : NetworkAt s cfg z p) :
    ∃ t, CertWalk s t ∧ Loop root t 0xeda vs ∧ NetworkAt t cfg z p ∧
      memLoad t.external Global.state 32 = memLoad s.external Global.state 32 ∧
      gpr t 3 = gpr s 3 ∧ Output root s t := by
  obtain ⟨t,w,pt,d,_,g⟩ := expired (Bio.atFrame h.frame) (net.access.write (by decide))
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [g]; rfl
  have f : Fr t 0xeda 36 (savedWords root vs) :=
    ⟨pt.mapped,pt.wide,pt.ready,pt.ip,h.frame.bank.next sp d
      (Nat.le_trans (by decide) h.frame.bank.free.low)⟩
  obtain ⟨nt,eq⟩ := net.netErr reach d
  exact ⟨t,w,h.move f sp d (by rw [g]; rfl) (by rw [g]; rfl) (by rw [g]; rfl),
    nt,eq,by rw [g]; rfl,Writes.network d (by decide)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
