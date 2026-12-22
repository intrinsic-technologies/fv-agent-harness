import Harness.Proofs.ProcessTransportRecvTick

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

structure Tail (root s : X86.State σ) (i n : Nat) (vs : List Word) : Prop where
  frame : Fr s i n (savedWords root vs)
  depth : (stackPtr s).toNat + 40 = (stackPtr root).toNat
  r13 : gpr s 13 = gpr root 13

theorem Loop.tail {i : Nat} (h : Loop root s i vs) : Tail root s i 36 vs :=
  ⟨h.frame,h.depth,h.r13⟩

theorem Loop.step [Separate σ] (h : Loop root s 0xe06 vs) (reach : Reach cfg z)
    (net : NetworkAt s cfg z p) :
    ∃ t q, CertWalk s t ∧ NetworkAt t cfg z q ∧
      memLoad t.external Global.state 32 = memLoad s.external Global.state 32 ∧
      Output root s t ∧ (Tail root t 0xeda 36 vs ∨ Tail root t 0xec2 36 vs ∨
        (Loop root t 0xe2c vs ∧ memLoad t.external Global.state 32 ≠ 4)) := by
  obtain ⟨a,w,mem,keep,choice⟩ := classify h.frame net.access
  have na := net.same reach mem
  have state : memLoad a.external Global.state 32 = memLoad s.external Global.state 32 := by rw [mem]
  rcases choice with ⟨f,len,pos⟩ | ⟨f,_,live⟩ | ⟨f,_⟩
  · have data := h.readOnly f mem keep
    obtain ⟨t,q,d⟩ := deliver f reach na len pos data.buf data.low data.away
    have dep : (stackPtr t).toNat + 40 = (stackPtr root).toNat := by
      rw [d.sp,data.depth]
    have r := d.preserved.trans data.r13
    obtain ⟨x,y,copy,drained,unchanged⟩ := d.effects
    have buffer : Output root a x :=
      Writes.buffer copy.changed (by rw [data.pointer]; exact Nat.le_refl _) (by rw [data.pointer,data.capacity]; omega)
    have writes : Output root s t :=
      (Writes.same mem).join (buffer.join
        ((Writes.network drained.changed (by decide)).join (.same unchanged)))
    refine ⟨t,q,w.join d.path,d.network,(d.state data.low).trans state,writes,?_⟩
    rcases d.branch with ret | ack
    · exact .inl ⟨ret,dep,r⟩
    · exact .inr (.inl ⟨ack,dep,r⟩)
  · exact ⟨a,p,w,na,state,.same mem,.inr (.inr ⟨h.readOnly f mem keep,live⟩)⟩
  · exact ⟨a,p,w,na,state,.same mem,.inl (h.readOnly f mem keep).tail⟩

theorem Tail.update [StackModel σ] [Separate σ] (h : Tail root s 0xec2 36 vs)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    ∃ t, WindowCall s t 35 (savedWords root vs) ∧
      SendArgs t (updateStamp z p) [] ∧ StampAt t (updateStamp z p) ∧
      NetworkAt t cfg z p ∧ Enabled z (.update p.rcvNxt p.window) ∧
      memLoad t.external Global.state 32 = memLoad s.external Global.state 32 := by
  obtain ⟨t,call⟩ := windowCall (n := 35) h.frame (net.access.read (by decide))
  obtain ⟨args,stamp,route,access,sock,peer,en⟩ :=
    call.ready reach net.sock online net.peer net.route net.access
  have floorT := call.frame.bank.free.low
  have dep := call.depth
  have same := SameTransport.above call.delta
    (Nat.le_trans (by decide : _ ≤ floor) (by omega))
  exact ⟨t,call,args,stamp,⟨sock,peer,route,access⟩,en,same.load _ _ (by decide)⟩

theorem Tail.updated [StackModel σ] (h : Tail root s 0xec2 36 vs)
    (call : WindowCall s a 35 (savedWords root vs))
    (frame : Fr t 0xed6 0 (savedWords root vs))
    (sp : stackPtr t = stackPtr a + 8)
    (kept : Kept a t) :
    ∃ u, CertWalk t u ∧ u.external = t.external ∧
      Tail root u 0xeda 0 vs ∧ gpr u 3 = gpr s 3 := by
  obtain ⟨u,path,f,g⟩ := afterUpdate frame
  have stack : stackPtr t = stackPtr s := by
    rw [sp,← BitVec.toNat_inj,BitVec.toNat_add_of_lt]
    · exact call.depth
    · change (stackPtr a).toNat + 8 < 2^64
      rw [call.depth]
      exact (stackPtr s).isLt
  have top : stackPtr u = stackPtr t := congrFun g 4
  exact ⟨u,path.walk,path.mem,⟨f,by rw [top,stack,h.depth],
      by rw [g,kept 13 (by decide),call.kept 13 (by decide),h.r13]⟩,
    by rw [g,kept 3 (by decide),call.kept 3 (by decide)]⟩

theorem Tail.returned [StackModel σ] (h : Tail root s 0xeda n (pcAt 0x16e4 :: vs)) :
    ∃ t, CertWalk s t ∧ Fr t 0x16e4 0 vs ∧ stackPtr t = stackPtr root + 8 ∧
      t.external = s.external ∧ gpr t 0 = gpr s 3 ∧ Kept root t :=
  finish h.frame (Nat.lt_of_lt_of_le (by decide) h.frame.wide) (by decide) h.depth h.r13

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
