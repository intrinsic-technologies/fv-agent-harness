import Harness.Proofs.ProcessToolsMainContinue
import Harness.Proofs.ProcessToolsFrames
import Harness.Proofs.ProcessResultsCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (word ReplyHead)
open ToolsShared ToolsArgs Harness.Spec.Headline Harness.Spec.Runtime
open ProcessResults (Descriptor PartialReply Past)
open Kernel.Spec.Guarantees.ProcessView (Next)
open _root_.JobChannel.Harness (Frame stream)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k j l : Nat} {s t : CPU} {head : ReplyHead}
    {raw pre : Bytes} {fs : List Frame}

inductive Reading : Bytes → CPU → Prop
  | prefixBytes {xs : Bytes} {s : CPU} (trap : HeaderTrap s xs.length)
      (desc : Descriptor s) (data : Resident s.external 0x103feff83 xs) : Reading xs s
  | bodyBytes {xs : Bytes} {head : ReplyHead} {s : CPU} (trap : PayloadTrap s head xs.length)
      (desc : Descriptor s) (data : Resident s.external 0x10001c0d0 xs) :
      Reading (head.bytes ++ xs) s

def Receiving (r : KernelRun) (k j : Nat) (fs : List Frame) (s : CPU) : Prop :=
  ∃ raw, Pipes.taken r k (j-k) .command = stream fs ++ raw ∧ Reading raw s

structure Complete (r : KernelRun) (k j : Nat) (fs : List Frame) (s : CPU) (f : Frame)
    : Prop extends Registers s where
  past : Past r k j fs.length f []
  valid : f.ok .command
  site : Binary.Site ToolsElf.inputCode s 0x1b9
  buffer : PartialReply s []
  flag : gpr s 14 = 1
  tag : (dword s 7).toNat = f.tag.toNat
  len : (dword s 6).toNat = f.body.length
  size : f.body.length ≤ 65536
  data : Resident s.external 0x10001c0d0 f.body

def AfterRead (r : KernelRun) (k l : Nat) (fs : List Frame) (t : CPU) : Prop :=
  ∃ u, Path OffGate t u ∧ (ExitTrap u ∨ Receiving r k l fs u ∨ ∃ f, Complete r k l fs u f)

theorem acceptedSize (ok : ToolsElf.afterHeader head = 0x10a) :
    0 < head.size ∧ head.size ≤ 65536 := by
  have valid := (ToolsElf.headerDecision head).mp ok
  simp only [Harness.Pipe.accepts,JobChannel.fits,Harness.argsMax] at valid
  exact (of_decide_eq_true valid).2

theorem nextHeader (site : Binary.Site ToolsElf.preludeCode s 0x77)
    (reg : Registers s) (desc : Descriptor s) (count : gpr s 8 = word raw.length)
    (bytes : Resident s.external 0x103feff83 raw) (bound : raw.length ≤ 5) :
    ∃ t, Path OffGate s t ∧ (ExitTrap t ∨ Reading raw t) := by
  rcases Nat.lt_or_eq_of_le bound with more | full
  · obtain ⟨t,p,mem,trap⟩ := header site reg count more
    exact ⟨t,p,.inr (.prefixBytes trap (descriptorSame desc mem) (by rw [mem]; exact bytes))⟩
  obtain ⟨head,rfl⟩ := ReplyHead.ofBytes full
  rw [full] at count
  obtain ⟨u,p,hit⟩ := decode site reg count head bytes
  rcases hit with ⟨_,exit⟩ | ⟨same,loop⟩
  · exact ⟨u,p,.inl exit⟩
  obtain ⟨t,q,mem,trap⟩ := loop.offer (acceptedSize loop.accepted).1
  refine ⟨t,p.join q,.inr ?_⟩
  simpa only [List.append_nil] using
    Reading.bodyBytes (xs := []) trap (descriptorSame desc (mem.trans same)) Resident.nil

private theorem bodyReady (ok : ∀ g ∈ fs, g.ok .command) (lo : k ≤ j)
    (next : Next r.state 1 j l)
    (streamEq : Pipes.taken r k (l-k) .command = stream fs ++ head.bytes ++ raw)
    (more : (Pipes.taken r k (j-k) .command).length < (Pipes.taken r k (l-k) .command).length)
    (loop : PayloadLoop s head raw.length) (desc : Descriptor s)
    (bytes : Resident s.external 0x10001c0d0 raw) : AfterRead r k l fs s := by
  rcases Nat.lt_or_eq_of_le loop.remaining with pending | length
  · obtain ⟨u,q,mem,trap⟩ := loop.offer pending
    refine ⟨u,q,.inr (.inl ⟨head.bytes ++ raw,?_,
      .bodyBytes trap (descriptorSame desc mem) (by rw [mem]; exact bytes)⟩)⟩
    rw [streamEq,List.append_assoc]
  have now := current_of_read ok loop.accepted length streamEq
  have past := Past.received lo next now more
  have valid : (⟨head.tag,raw⟩ : Frame).ok .command := by
    change Harness.Pipe.command.accepts head.tag raw.length = true
    rw [length]
    exact (ToolsElf.headerDecision head).mp loop.accepted
  rw [length] at loop
  obtain ⟨u,q,site,buf,reg,flag,tag,len,size,data⟩ := invokeReady loop desc bytes length
  exact ⟨u,q,.inr (.inr ⟨⟨head.tag,raw⟩,reg,past,valid,site,buf,flag,tag,len,size,data⟩)⟩

theorem HeaderTrap.received (trap : HeaderTrap s pre.length)
    (desc : Descriptor s) (old : Resident s.external 0x103feff83 pre)
    (seen : Pipes.taken r k (j-k) .command = stream fs ++ pre)
    (back : ReadBack r k j l s t (word pre.length + 0x103feff83) (5-pre.length)) :
    AfterRead r k l fs t := by
  have lt := trap.size
  have headerBase : (0x103feff83 : Word).toNat = 0x103feff83 := rfl
  rcases back.progress (body := false) (pre := pre) trap.site trap.call trap.toRegisters desc
      trap.flag trap.count old (by decide) (by omega) (by omega) with
    ⟨_,u,p,exit⟩ | ⟨xs,_,bound,taken,u,p,_,site,reg,buf,count,_,data⟩
  · exact ⟨u,p,.inl exit⟩
  obtain ⟨v,q,out⟩ := nextHeader site reg buf count data (by rw [List.length_append]; omega)
  refine ⟨v,p.join q,out.imp_right (fun reading => .inl ⟨pre ++ xs,?_,reading⟩)⟩
  rw [taken,seen,List.append_assoc]

theorem PayloadTrap.received (trap : PayloadTrap s head pre.length)
    (desc : Descriptor s) (old : Resident s.external 0x10001c0d0 pre)
    (ok : ∀ g ∈ fs, g.ok .command) (lo : k ≤ j) (next : Next r.state 1 j l)
    (seen : Pipes.taken r k (j-k) .command = stream fs ++ (head.bytes ++ pre))
    (back : ReadBack r k j l s t (word pre.length + 0x10001c0d0) (head.size-pre.length)) :
    AfterRead r k l fs t := by
  have lt := trap.more
  have size := (acceptedSize trap.accepted).2
  have inputBase : (0x10001c0d0 : Word).toNat = 0x10001c0d0 := rfl
  rcases back.progress (body := true) (pre := pre) trap.site trap.call trap.toRegisters desc
      trap.flag trap.count old (by decide) (by omega) (by omega) with
    ⟨_,u,p,exit⟩ | ⟨xs,pos,bound,taken,u,p,mem,site,reg,buf,count,kept,data⟩
  · exact ⟨u,p,.inl exit⟩
  have loop : PayloadLoop u head (pre ++ xs).length := by
    refine ⟨reg,site,count,by rw [List.length_append]; omega,kept.trans trap.size,trap.accepted,?_⟩
    rw [mem]
    have headerBase : (0x103feff83 : Word).toNat = 0x103feff83 := rfl
    have addr := offsetNat 0x10001c0d0 pre.length (by omega)
    exact back.change.bytes trap.header (by rw [head.length]; decide)
      (by unfold SpanAt; rw [head.length]; intros; omega)
  obtain ⟨v,q,out⟩ := bodyReady ok lo next (raw := pre ++ xs) (head := head)
    (by simp only [taken,seen,List.append_assoc]) (by rw [taken,List.length_append]; omega)
    loop buf data
  exact ⟨v,p.join q,out⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
