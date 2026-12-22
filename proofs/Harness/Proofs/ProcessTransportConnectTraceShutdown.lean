import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceReturn
import Harness.Proofs.ProcessTransportConnectFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame
open JobChannel.Network.TCP Secure

variable {s t root : Slot.CPU} {n : Nat} {vs : List Word}
    {pad bx bp ra r14 r15 : Word} {cfg : FilterConfig} {sock z : Socket}

theorem protectedRetireSocket (p : Fr s 0xc17 n (ra :: vs)) (limit : ra.toNat < memoryLimit Slot.Mem)
    (a : GlobalAccess s) (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 sock.frames.length)
    (online : sock.phase = .online) (ok : Reach cfg sock) :
    ∃ t, (ra = pcAt 0x1878 → ProtectedWalk s t) ∧ RetiredSocket s t cfg sock ra ∧ stackPtr t = stackPtr s + 8 ∧ Keep s t [4] := by
  obtain ⟨t,w,c,r,ip,sp,k,d,z⟩ := protectedCloseReturn p limit (a.write (by decide))
  have tx' := (loadAbove d Global.net_stats 64 (by decide) (by decide)).trans tx
  refine ⟨t,c,⟨w,fun r => CleanProtectedWalk.forgetWalk (c r).walk,r,ip,d,Reach.next .close ok online,⟨tx',z,?_,?_,?_,?_⟩,
    by simp [Socket.streams,netClose,online],rfl⟩,sp,k⟩
  all_goals simp [netClose]

theorem protectedDeadClose (p : Fr s 0xba6 n (ra :: vs)) (limit : ra.toNat < memoryLimit Slot.Mem)
    (a : GlobalAccess s) (atS : SocketAt s sock) (online : sock.phase = .online)
    (ok : Reach cfg sock) (dead : memLoad s.external Global.state 32 = 4) :
    ∃ t, (ra = pcAt 0x1878 → ProtectedWalk s t) ∧ RetiredSocket s t cfg sock ra ∧ stackPtr t = stackPtr s + 8 ∧ Keep s t [0,4] := by
  obtain ⟨b,pb,gb⟩ := protectedCloseCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (a.read (by decide))
  change memLoad s.external 0x10002f2c4 32 = 4 at dead
  rw [dead] at pb
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [gb]; rfl
  have q : Fr b 0xc17 n (ra::vs) := ⟨pb.mapped,p.wide,pb.ready,pb.ip,p.bank.same sp pb.mem⟩
  obtain ⟨t,path,h,st,k⟩ := protectedRetireSocket (sock := sock) q limit (a.same pb.mem) (by rw [pb.mem,atS.tx]) online ok
  refine ⟨t,fun r => pb.safe.join (path r),⟨pb.walk.forget.join h.path,fun r =>
    CertWalk.join (zone := SiteScope.all) (CleanProtectedWalk.forgetWalk pb.walk) (h.cert r),h.ready,h.rip,(Binary.Change.still pb.mem).then h.delta,
    h.reach,h.atT,h.streams,h.frames⟩,by rw [st,sp],?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa only [List.mem_singleton] using free.2),gb,setReg,ite_eq_right free.1]

theorem protectedFinalClose (p : Fr s 0xc11 n (pad :: bx :: bp :: ra :: vs))
    (limit : ra.toNat < memoryLimit Slot.Mem) (a : GlobalAccess s)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 sock.frames.length)
    (online : sock.phase = .online) (ok : Reach cfg sock) :
    ∃ t, (ra = pcAt 0x1878 → ProtectedWalk s t) ∧ RetiredSocket s t cfg sock ra ∧ stackPtr t = stackPtr s + 32 ∧
      gpr t 3 = bx ∧ gpr t 5 = bp ∧ Keep s t [4,3,5] := by
  obtain ⟨b,q,d,c,x,y,kb⟩ := protectedCloseRestore p
  obtain ⟨t,path,h,st,k⟩ := protectedRetireSocket (sock := sock) q limit (a.same d.mem) (by rw [d.mem,tx]) online ok
  refine ⟨t,fun r => c.join (path r),⟨d.path.join h.path,fun r =>
    CertWalk.join (zone := SiteScope.all) (CleanProtectedWalk.forgetWalk c.walk) (h.cert r),h.ready,h.rip,(Binary.Change.still d.mem).then h.delta,
    h.reach,h.atT,h.streams,h.frames⟩,by rw [st,d.rsp,BitVec.add_assoc]; rfl,
    (k 3 (by decide)).trans x,(k 5 (by decide)).trans y,?_⟩
  intro j free
  have ne : j ≠ 4 := fun eq => free (List.mem_cons.mpr (.inl eq))
  exact (k j (by simpa only [List.mem_singleton] using ne)).trans (kb j free)

theorem finish (h : CloseContext root s)
    (f : Fr s 0xc11 n (closeSaved root pad vs)) (access : GlobalAccess s)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length)
    (online : z.phase = .online) (ok : Reach cfg z) :
    ∃ t, RetiredSocket s t cfg z (pcAt 0x1878) ∧ ProtectedWalk s t ∧
      stackPtr t = stackPtr root + 8 ∧ Kept root t ∧
      ConnectWrites root t (stackPtr root).toNat := by
  obtain ⟨t,path,d,sp,bx,bp,k⟩ := protectedFinalClose f (Nat.lt_of_lt_of_le (by decide) f.wide)
    access tx online ok
  have depth := h.depth
  have room := h.room
  have bound := (stackPtr root).isLt
  have eq : stackPtr s + 24 = stackPtr root := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega
  refine ⟨t,d,path rfl,by rw [sp,← eq,BitVec.add_assoc]; rfl,?_,
    h.writes.join (d.protect (by omega))⟩
  intro j mem
  by_cases x : j = 3
  · subst j; exact bx
  by_cases y : j = 5
  · subst j; exact bp
  have free : ∀ r ∈ preserved, r ≠ 3 → r ≠ 5 → r ∉ ([4,3,5] : List Reg) := by decide
  exact (k j (free j mem x y)).trans (h.keep j mem x y)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
