import Harness.Proofs.ProcessTransportPushDecision
import Harness.Proofs.ProcessTransportCursorKeep

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP
open _root_.Harness.Proofs.Headline.Transport (Socket)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t : X86.State σ} {i j n : Nat} {vs : List Word} {z : Socket}

def pushSlots (s : X86.State σ) (vs : List Word) : List Word :=
  gpr s 3 :: gpr s 12 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs

structure PushFrame (root s : X86.State σ) (i n : Nat) (vs : List Word) : Prop where
  frame : Fr s i (n+20) (pushSlots root vs)
  sp : (stackPtr s).toNat + 40 = (stackPtr root).toNat
  keep : gpr s 13 = gpr root 13
  zero : gpr s 3 = 0

theorem PushFrame.here (q : PushFrame root s i n vs) : At s i :=
  ⟨q.frame.mapped,q.frame.ready,q.frame.wide,q.frame.rip⟩

theorem PushFrame.same {rs : List Reg} (q : PushFrame root s i n vs)
    (p : CertPath s t j) (k : Keep s t rs)
    (unchanged : 4 ∉ rs ∧ 13 ∉ rs ∧ 3 ∉ rs := by decide) : PushFrame root t j n vs := by
  obtain ⟨x,y,z⟩ := unchanged
  have sp : stackPtr t = stackPtr s := k 4 x
  exact ⟨⟨p.mapped,p.wide,p.ready,p.ip,q.frame.bank.same sp p.mem⟩,by rw [sp]; exact q.sp,
    (k 13 y).trans q.keep,(k 3 z).trans q.zero⟩

theorem pushEnter [StackModel σ] [Separate σ]
    (p : Fr s 0xceb (n+25) vs) (g : GlobalAccess s) (socket : SocketAt s z)
    (online : z.phase = .online) (cap : z.q.buf.length ≤ capacity) :
    ∃ t, CertWalk s t ∧ Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat ∧
      (PushFrame s t 0xdd1 n vs ∨ (PushFrame s t 0xd35 n vs ∧ PushReady t z.q)) := by
  obtain ⟨a,ha⟩ := certPushSaves (n := n+20) p
  obtain ⟨b,pb,bx,kb⟩ := pushGuard ha.here (ha.delta.read (g.read (x := netState) (by decide)))
  have sp : stackPtr b = stackPtr a := kb 4 (by decide)
  have fb : PushFrame s b
      (if memLoad a.external netState 32 ≠ 2 ∧ memLoad a.external netState 32 ≠ 3
        then 0xdd1 else 0xd0a) n vs :=
    ⟨⟨pb.mapped,pb.wide,pb.ready,pb.ip,ha.frame.bank.same sp pb.mem⟩,
      by rw [sp]; exact ha.sp,(kb 13 (by decide)).trans (ha.keep 13 (by decide)),bx⟩
  have db := ha.delta.then (.still pb.mem)
  by_cases inactive : memLoad a.external netState 32 ≠ 2 ∧ memLoad a.external netState 32 ≠ 3
  · rw [ite_eq_left inactive] at fb
    exact ⟨b,ha.cert.join pb.walk,by rw [sp]; exact db,.inl fb⟩
  rw [ite_eq_right inactive] at fb
  have low := ha.frame.bank.free.low
  have sb := socket.keep cap db (.above (Nat.le_trans (by decide) low))
  obtain ⟨c,pc,fc,kc⟩ := pushFlight fb.here (g.keep db) (sb.queue online) cap
  have hc := fb.same pc kc
  have sc : stackPtr c = stackPtr a := (show stackPtr c = stackPtr b from kc 4 (by decide)).trans sp
  have dc := db.then (.still pc.mem)
  have wc := ha.cert.join (pb.walk.join pc.walk)
  by_cases empty : z.q.buf.length ≤ z.q.flight
  · rw [ite_eq_left empty] at hc
    exact ⟨c,wc,by rw [sc]; exact dc,.inl hc⟩
  rw [ite_eq_right empty] at hc
  obtain ⟨t,pt,ptr,limit,kt⟩ := pushBase hc.here
  have st : stackPtr t = stackPtr a := (show stackPtr t = stackPtr c from kt 4 (by decide)).trans sc
  refine ⟨t,wc.join pt.walk,by rw [st]; exact dc.then (.still pt.mem),
    .inr ⟨hc.same pt kt,⟨⟨?_,?_,?_⟩,ptr,limit,Nat.lt_of_not_le empty⟩⟩⟩
  · unfold dword; rw [kt 7 (by decide)]; exact fc.seq
  · rw [kt 2 (by decide),fc.used]
  · rw [kt 0 (by decide),fc.len]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
