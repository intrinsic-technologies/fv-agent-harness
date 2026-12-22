import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollReply
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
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

theorem replyCall [StackModel σ] [Separate σ] (protect : StablePush) (p : Fr s 0xaa1 (n+1) vs)
    (room : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, PollWalk (stackPtr s).toNat s t ∧ ReplyCall s t n vs := by
  have here : At s 0xaa1 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) here).edit (op := opaa1 p.wide) 0xaa6 6 16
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
  have pushWalk := PollWalk.push protect edge call (by rw [sp]; exact room)
  rw [sp] at pushWalk
  have path := (pc.pollAt (stackPtr s).toNat).join pushWalk
  refine ⟨t,path,CleanProtectedWalk.forgetWalk path.walk,frame,?_,?_,?_,depth,(Binary.Change.still pc.mem).then ch⟩
  · rw [call.keep 6 (by decide),gc,gb,ga]; rfl
  · rw [call.keep 1 (by decide),gc]; rfl
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [call.keep r (by simpa using free.2.2.1),gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2.2,ite_false]

theorem replyReturn [StackModel σ] (p : At s 0xaaf) :
    ∃ t, StablePath 0 s t (if (dword s 0).msb then 0xb1b else 0x9b1) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).plain (op := opaaf p.wide) 0xab1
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
