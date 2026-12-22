import Harness.Proofs.ServiceHttpGetByte
import Harness.Proofs.HighLinesGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath CertStep ProtectedWalk SafeReturn)
open Transport.HighLines (bufferStep)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Point Environment Mixed MbedTlsContract globalEnd dataStart)
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs ys : Bytes} {vs : List Word}
    {i j k n lo hi : Nat} {byte : Option UInt8} {env : Environment σ}

structure Counted (s t : X86.State σ) (k : Nat) : Prop where
  path : ProtectedWalk s t
  here : At t (if k ≥ 65536 then 0x2254 else 0x2219)
  change : Binary.Change s t metaPtr.toNat (metaPtr.toNat+4)
  regs : Keep s t [0]
  count : metaCount t = k+1

variable [Separate σ]

theorem incrementCount (p : At s 0x2204) (space : LineSpace s) (count : metaCount s = k)
    (bound : k ≤ 65536) : ∃ t, Counted s t k := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2204 p.wide) 0x220a 0
    ((memLoad s.external metaPtr 32).setWidth 64)
    (pinned2204 p.wide) ⟨p.ip,space.metaRead⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op220a p.wide) 0x220c 0
    ((dword a 0 + 1).setWidth 64) (pinned220a p.wide) pa.ip rfl rfl
  have old : dword a 0 = memLoad s.external metaPtr 32 := by rw [dword,ga]; exact low32 _
  have inc : dword b 0 = dword a 0 + 1 := by rw [dword,gb]; exact low32 _
  have val : (dword b 0).toNat = k+1 := by
    unfold metaCount at count
    rw [inc,old,BitVec.toNat_add_of_lt] <;> rw [count] <;>
      simp only [show (1 : BitVec 32).toNat = 1 by rfl] <;> omega
  have w := space.metaWrite.of_external_eq pb.mem
  obtain ⟨c,pc,st⟩ := pb.toAt.store (op := op220c p.wide) 0x2212 metaPtr (dword b 0)
    w (by decide) (pinned220c p.wide) ⟨pb.ip,w⟩ rfl rfl
  have edge := CertStep.ofStep pb.toAt (op220c p.wide) ⟨pb.ip,w⟩ (pinned220c p.wide)
    (by decide) (by rw [pc.ip]; decide) st.next
  obtain ⟨d,pd,gd,ed⟩ := (ProtectedPath.start pc).plain (op := op2212 p.wide) 0x2217
    (pinned2212 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op2217 p.wide) 0x2254 0x2219 7
    (pinned2217 p.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 0) 65536 := sameFlags ed.flags
  have eax : dword c 0 = dword b 0 := by rw [dword,st.regs]; rfl
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,
    eax,val] at pt
  change ProtectedPath c t (if !decide (k+1 ≤ 65536) then _ else _) at pt
  have site : (if !decide (k+1 ≤ 65536) then 0x2254 else 0x2219 : Nat) =
      (if k ≥ 65536 then 0x2254 else 0x2219) := by simp; split <;> split <;> omega
  rw [site] at pt
  refine ⟨t,pb.safe.join ((bufferStep edge pc.ip st.change).join pt.safe),pt.toAt,
    ((Binary.Change.still pb.mem).then st.change).then (.still pt.mem),?_,?_⟩
  · intro r off
    simp only [List.mem_singleton] at off
    rw [gt,gd,st.regs,gb,ga,setReg,ite_eq_right off,setReg,ite_eq_right off]
  · rw [metaCount,pt.mem,readBack st rfl (by decide),val]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
