import Harness.Proofs.ProcessTransportConnectReturn
import Harness.Proofs.ProcessTransportConnectModel
import Harness.Proofs.ProcessTransportConnectLoop
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t : X86.State σ} {n : Nat} {vs : List Word} {ra bx pad bp : Word}
    {cfg : FilterConfig} {sock : Socket}

structure RetiredSocket (s t : X86.State σ) (cfg : FilterConfig) (sock : Socket)
    (ra : Word) : Prop where
  path : Walk s t
  cert : ra = pcAt 0x1878 → CertWalk s t
  ready : ReadyToStep t
  rip : t.RIP = ra
  delta : Binary.Change s t 0x10002f2c4 0x10002f2c8
  reach : Reach cfg (netClose sock)
  atT : SocketAt t (netClose sock)
  streams : (netClose sock).streams = sock.streams
  frames : (netClose sock).frames = sock.frames

theorem retireSocket (p : Fr s 0xc17 n (ra :: vs)) (limit : ra.toNat < memoryLimit σ)
    (a : GlobalAccess s) (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 sock.frames.length)
    (online : sock.phase = .online) (ok : Reach cfg sock) :
    ∃ t, RetiredSocket s t cfg sock ra ∧ stackPtr t = stackPtr s + 8 ∧ Keep s t [4] := by
  obtain ⟨t,w,c,r,ip,sp,k,d,z⟩ := closeReturn p limit (a.write (by decide))
  have tx' := (loadAbove d Global.net_stats 64 (by decide) (by decide)).trans tx
  refine ⟨t,⟨w,c,r,ip,d,Reach.next .close ok online,⟨tx',z,?_,?_,?_,?_⟩,
    by simp [Socket.streams,netClose,online],rfl⟩,sp,k⟩
  all_goals simp [netClose]

theorem deadClose (p : Fr s 0xba6 n (ra :: vs)) (limit : ra.toNat < memoryLimit σ)
    (a : GlobalAccess s) (atS : SocketAt s sock) (online : sock.phase = .online)
    (ok : Reach cfg sock) (dead : memLoad s.external Global.state 32 = 4) :
    ∃ t, RetiredSocket s t cfg sock ra ∧ stackPtr t = stackPtr s + 8 ∧ Keep s t [0,4] := by
  obtain ⟨b,pb,gb⟩ := closeCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (a.read (by decide))
  change memLoad s.external 0x10002f2c4 32 = 4 at dead
  rw [dead] at pb
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [gb]; rfl
  have q : Fr b 0xc17 n (ra::vs) := ⟨pb.mapped,p.wide,pb.ready,pb.ip,p.bank.same sp pb.mem⟩
  obtain ⟨t,h,st,k⟩ := retireSocket (sock := sock) q limit (a.same pb.mem) (by rw [pb.mem,atS.tx]) online ok
  refine ⟨t,⟨pb.walk.forget.join h.path,fun r => pb.walk.join (h.cert r),h.ready,h.rip,(Binary.Change.still pb.mem).then h.delta,
    h.reach,h.atT,h.streams,h.frames⟩,by rw [st,sp],?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa only [List.mem_singleton] using free.2),gb,setReg,ite_eq_right free.1]

theorem finalClose (p : Fr s 0xc11 n (pad :: bx :: bp :: ra :: vs))
    (limit : ra.toNat < memoryLimit σ) (a : GlobalAccess s)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 sock.frames.length)
    (online : sock.phase = .online) (ok : Reach cfg sock) :
    ∃ t, RetiredSocket s t cfg sock ra ∧ stackPtr t = stackPtr s + 32 ∧
      gpr t 3 = bx ∧ gpr t 5 = bp ∧ Keep s t [4,3,5] := by
  obtain ⟨b,q,d,c,x,y,kb⟩ := closeRestore p
  obtain ⟨t,h,st,k⟩ := retireSocket (sock := sock) q limit (a.same d.mem) (by rw [d.mem,tx]) online ok
  refine ⟨t,⟨d.path.join h.path,fun r => c.join (h.cert r),h.ready,h.rip,(Binary.Change.still d.mem).then h.delta,
    h.reach,h.atT,h.streams,h.frames⟩,by rw [st,d.rsp,BitVec.add_assoc]; rfl,
    (k 3 (by decide)).trans x,(k 5 (by decide)).trans y,?_⟩
  intro j free
  have ne : j ≠ 4 := fun eq => free (List.mem_cons.mpr (.inl eq))
  exact (k j (by simpa only [List.mem_singleton] using ne)).trans (kb j free)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
