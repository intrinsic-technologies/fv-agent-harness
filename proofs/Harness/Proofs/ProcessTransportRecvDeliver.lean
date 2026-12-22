import Harness.Proofs.ProcessTransportRecvData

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
    {s t : X86.State σ} {n : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}

theorem NetworkAt.same (h : NetworkAt s cfg z p) (reach : Reach cfg z)
    (mem : t.external = s.external) : NetworkAt t cfg z p :=
  h.above reach (.still (lo := 0x100060130) (hi := 0x100060130) mem) (Nat.le_refl _)

structure Delivered (s t : X86.State σ) (n : Nat) (vs : List Word) (cfg : FilterConfig)
    (z : Socket) (q : Peer) : Prop where
  path : CertWalk s t
  effects : ∃ a b, ToDrain s a ∧ Drained a b ∧ t.external = b.external
  sp : stackPtr t = stackPtr s
  preserved : gpr t 13 = gpr s 13
  count : (gpr t 3).toNat = min (gpr s 0).toNat (gpr s 15).toNat
  network : NetworkAt t cfg z q
  branch : Fr t 0xeda n vs ∨ Fr t 0xec2 n vs

theorem deliver [Separate σ] (frame : Fr s 0xe56 n vs) (reach : Reach cfg z)
    (network : NetworkAt s cfg z p)
    (len : gpr s 0 = memLoad s.external Global.rcv_len 64)
    (pos : gpr s 0 ≠ 0)
    (buf : WritableRange s (gpr s 14) (gpr s 15).toNat)
    (low : 0x100060130 ≤ (gpr s 14).toNat) (away : Apart s vs) :
    ∃ t q, Delivered s t n vs cfg z q := by
  have here : Http.Cpu.At s 0xe56 := ⟨frame.mapped,frame.ready,frame.wide,frame.rip⟩
  obtain ⟨a,copy⟩ := toDrain_of_access here pos buf (Nat.le_trans (by decide) low) network.access
  have fa := copy.frame frame away
  have na := network.above reach copy.changed low
  have same := SameTransport.above copy.changed (Nat.le_trans (by decide) low)
  have length : gpr a 0 = memLoad a.external Global.rcv_len 64 := by
    rw [copy.kept 0 (by decide),len,same.load Global.rcv_len 64 (by decide)]
  have used : (gpr a 3).toNat ≤ (gpr a 0).toNat := by
    rw [copy.count,copy.kept 0 (by decide)]
    exact Nat.min_le_left _ _
  obtain ⟨b,d⟩ := drain copy.point (na.access.write (by decide)) (na.access.write (by decide))
  have fb := d.frame fa
  obtain ⟨q,nb⟩ := d.network na reach length used
  obtain ⟨t,branch,k⟩ := windowChecks d.point
  have sp : stackPtr t = stackPtr b := k 4 (by decide)
  have all : stackPtr t = stackPtr s := sp.trans
    ((d.kept 4 (by decide)).trans (copy.kept 4 (by decide)))
  have r13 := (k 13 (by decide)).trans ((d.kept 13 (by decide)).trans (copy.kept 13 (by decide)))
  have count : (gpr t 3).toNat = min (gpr s 0).toNat (gpr s 15).toNat := by
    rw [k 3 (by decide),d.kept 3 (by decide),copy.count]
  rcases branch with path | path
  · exact ⟨t,q,copy.path.join (d.path.join path.walk),⟨a,b,copy,d,path.mem⟩,all,r13,count,
      nb.same reach path.mem,
      .inl ⟨path.mapped,fb.wide,path.ready,path.ip,fb.bank.same sp path.mem⟩⟩
  · exact ⟨t,q,copy.path.join (d.path.join path.walk),⟨a,b,copy,d,path.mem⟩,all,r13,count,
      nb.same reach path.mem,
      .inr ⟨path.mapped,fb.wide,path.ready,path.ip,fb.bank.same sp path.mem⟩⟩

theorem Delivered.state (h : Delivered s t n vs cfg z p) (low : 0x100060130 ≤ (gpr s 14).toNat) :
    memLoad t.external Global.state 32 = memLoad s.external Global.state 32 := by
  obtain ⟨a,b,copy,d,mem⟩ := h.effects
  have same := SameTransport.above copy.changed (Nat.le_trans (by decide) low)
  rw [mem,loadAcross (bits := 32) (x := Global.state) d.changed (by decide) (.inr (by decide))]
  exact same.load Global.state 32 (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
