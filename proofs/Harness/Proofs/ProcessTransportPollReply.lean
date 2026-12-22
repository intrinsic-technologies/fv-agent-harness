import Harness.Proofs.ProcessTransportPollHandshakeModel
import Harness.Proofs.ProcessTransportPollOps
import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem replySeq (p : At s 0xa9b) (access : GlobalAccess s)
    (sock : SocketAt s z) (phase : z.phase = .online) :
    ∃ t, CertPath s t 0xaa1 ∧ Keep s t [7] ∧ dword t 7 = z.q.nxt.toBitVec := by
  obtain ⟨t,pt,gt⟩ := (CertPath.start p).edit (op := opa9b p.wide) 0xaa1 7
    ((memLoad s.external snd_nxt 32).setWidth 64)
    (pinneda9b p.wide) ⟨p.ip,access.read (x := snd_nxt) (by decide)⟩ rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · intro r ne
    rw [gt,setReg,ite_eq_right (by simpa using ne)]
  · rw [dword,gt,(sock.queue phase).nxt]
    change (z.q.nxt.toBitVec.setWidth 64).setWidth 32 = _
    simp

structure ReplyCall (s t : X86.State σ) (n : Nat) (vs : List Word) : Prop where
  walk : CertWalk s t
  frame : Fr t 0x3f4 n (pcAt 0xaaf :: vs)
  flags : gpr t 6 = 16
  len : gpr t 1 = 0
  keep : Keep s t [1,2,4,6]
  depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  delta : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem replyCall [StackModel σ] [Separate σ] (p : Fr s 0xaa1 (n+1) vs) :
    ∃ t, ReplyCall s t n vs := by
  have here : At s 0xaa1 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (CertPath.start here).edit (op := opaa1 p.wide) 0xaa6 6 16
    (pinnedaa1 p.wide) here.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opaa6 p.wide) 0xaa8 2
    ((dword a 2 ^^^ dword a 2).setWidth 64) (pinnedaa6 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opaa8 p.wide) 0xaaa 1
    ((dword b 1 ^^^ dword b 1).setWidth 64) (pinnedaa8 p.wide) pb.ip rfl rfl
  rw [BitVec.xor_self] at gc
  have sp : stackPtr c = stackPtr s := by change gpr c 4 = _; rw [gc,gb,ga]; rfl
  have f : Fr c 0xaaa (n+1) vs := ⟨pc.mapped,p.wide,pc.ready,pc.ip,p.bank.same sp pc.mem⟩
  obtain ⟨t,call⟩ := pc.toAt.call f.bank.room 0x3f4 0xaaf 0xfffff945
    (pinnedaaa p.wide) rfl rfl (by decide)
  obtain ⟨frame,push,ch⟩ := Clock.pushedFrame f call
  have depth : (stackPtr t).toNat + 8 = (stackPtr c).toNat := push.rsp
  rw [sp] at depth ch
  have edge := CertStep.ofStep pc.toAt (opaaa p.wide) ⟨pc.ip,f.bank.room⟩
    (pinnedaaa p.wide) (by decide) (by rw [call.rip]; decide) call.step
  refine ⟨t,pc.walk.join (.one edge),frame,?_,?_,?_,depth,(Binary.Change.still pc.mem).then ch⟩
  · rw [call.keep 6 (by decide),gc,gb,ga]; rfl
  · rw [call.keep 1 (by decide),gc]; rfl
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [call.keep r (by simpa using free.2.2.1),gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2.2,ite_false]

theorem ReplyCall.ready (h : ReplyCall s t n vs)
    (reach : Reach cfg z) (sock : SocketAt s {z with phase := .online})
    (params : PeerAt s peer) (route : SendRoute s cfg) (access : GlobalAccess s)
    (seq : dword s 7 = z.q.nxt.toBitVec) :
    GlobalAccess t ∧ SendRoute t cfg ∧ SocketAt t {z with phase := .online} ∧
      PeerAt t peer ∧ SendArgs t (Recv.updateStamp z peer) [] ∧ StampAt t (Recv.updateStamp z peer) := by
  have bottom : floor ≤ (stackPtr s).toNat - 8 := by
    have low := h.frame.bank.free.low
    have depth := h.depth
    omega
  have same := SameTransport.above h.delta (Nat.le_trans (by decide) bottom)
  have here := sock.preserve reach.tracked.valid.1 same
  have pt := params.preserve same
  have word (x : UInt32) : BitVec.ofNat 32 x.toNat = x.toBitVec := by
    change BitVec.ofNat 32 x.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨access.keep h.delta,route.keep h.delta (Nat.le_trans (by decide) bottom),
    here,pt,?_,here.port (by change _root_.Harness.Proofs.Headline.Transport.Phase.online ≠ .idle; decide),here.tx,?_,pt.size,pt.window⟩
  · apply SendArgs.empty
    · change dword t 7 = BitVec.ofNat 32 z.q.nxt.toNat
      rw [word,← seq,dword,h.keep 7 (by decide)]
      rfl
    · rw [dword,h.flags]; rfl
    · exact h.len
  · rw [ite_eq_right (show (Recv.updateStamp z peer).flags &&& 16 ≠ 0 by
      change (16 : UInt8) &&& 16 ≠ 0; decide)]
    exact (word _).trans pt.rcvNxt.symm

theorem replyReturn [StackModel σ] (p : At s 0xaaf) :
    ∃ t, CertPath s t (if (dword s 0).msb then 0xb1b else 0x9b1) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opaaf p.wide) 0xab1
    (pinnedaaf p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := opab1 p.wide) 0x9b1 0xab7 9
    (pinnedab1 p.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_9,sf,BitVec.and_self] at pb
  cases sign : (dword s 0).msb with
  | false => rw [sign] at pb; exact ⟨b,pb,gb.trans ga⟩
  | true =>
    rw [sign] at pb
    obtain ⟨t,pt,gt,_⟩ := pb.plain (op := opab7 p.wide) 0xb1b
      (pinnedab7 p.wide) pb.ip rfl rfl
    exact ⟨t,pt,gt.trans (gb.trans ga)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
