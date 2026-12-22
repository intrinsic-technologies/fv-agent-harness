import Harness.Proofs.Broker.Wipe
import Harness.Proofs.Service.ElfBytes

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

variable [DataModel σ] {i j n k lo hi : Nat} {vs : List Word} {v x : Word}

structure Frame (s : X86.State σ) (i n : Nat) (vs : List Word) : Prop where
  mapped : Mapped ServiceElf.image s
  wide : 0x100100000 ≤ memoryLimit σ
  ready : ReadyToStep s
  rip : s.RIP = pcAt i
  bank : Bank s n vs

theorem Frame.site {c : Region} (p : Frame s i n vs)
    (slice : c.found ServiceElf.image) : Binary.Site c s i :=
  ⟨p.ready,p.rip,p.wide,ServiceElf.slice_code p.mapped slice⟩

theorem Frame.readOnly {c : Region} (p : Frame s i n vs)
    (h : Cursor c s t j) (sp : stackPtr t = stackPtr s) :
    Frame t j n vs := by
  refine ⟨?_,p.wide,h.ready,h.rip,p.bank.same sp h.mem⟩
  intro a ha
  rw [h.mem]
  exact p.mapped a ha

theorem Frame.pop (p : Frame s i n (v::vs)) (r : ReadyToStep t)
    (ip : t.RIP = pcAt j) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s + 8) : Frame t j 0 vs := by
  refine ⟨?_,p.wide,r,ip,p.bank.pop sp (.still (lo := 0) mem) (Nat.zero_le _)⟩
  intro a ha
  rw [mem]
  exact p.mapped a ha

theorem popFrame {c : Region} (p : Frame s i n (v::vs)) (slice : c.found ServiceElf.image)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j) :
    ∃ t, Frame t j 0 vs ∧ Restored s t d v := by
  obtain ⟨t,ready,ip,h⟩ :=
    (p.site slice).popReg p.bank.used.1 j d len run exactly base bytes dest
  rw [p.bank.top] at h
  exact ⟨t,p.pop ready ip h.mem h.rsp,h⟩

def textEnd : Nat := 0x100026d6b

variable [Separate σ]

theorem Frame.next (h : Frame s i n vs) (ch : Binary.Change s t lo hi)
    (cut : textEnd ≤ lo) : Mapped ServiceElf.image t := by
  have low := ch.expand (a := textEnd) cut (Nat.le_refl _)
  exact low.mapped h.mapped (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)

theorem Frame.afterByte {b : BitVec 8}
    (h : Frame s i n vs) (st : PutByte s t j (bump x k) b)
    (r : WritableRange s x hi) (lt : k < hi) (cut : textEnd ≤ x.toNat)
    (away : x.toNat+hi ≤ (stackPtr s).toNat ∨ (stackPtr s).toNat+8*vs.length ≤ x.toNat) :
    Frame t j n vs := by
  have addr := r.address lt
  have sp : stackPtr t = stackPtr s := congrFun st.regs 4
  refine ⟨h.next st.change (by omega),h.wide,st.ready,st.rip,?_⟩
  rcases away with lower|above
  · exact h.bank.next sp st.change (by omega)
  · exact ⟨by rw [sp]; exact h.bank.free.move st.change,
      by rw [sp]; exact Mover.upperBelow st.change h.bank.used (by omega)⟩

theorem pushFrameStep (p : Frame s i (n+1) vs)
    (step : stepTo s t) (ready : ReadyToStep t) (ip : t.RIP = pcAt j)
    (keep : Keep s t [4]) (sp : stackPtr t = pushAddr s)
    (slot : memLoad t.external (pushAddr s) 64 = v)
    (mem : t.external = memStore s.external (pushAddr s) v) :
    Frame t j n (v::vs) ∧ Descent s t 1 := by
  have ch := saved_change p.bank mem
  have low : floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have off : (8 : Word) ≤ stackPtr s := by change 8 ≤ (stackPtr s).toNat; omega
  refine ⟨⟨p.next ch (by decide),p.wide,ready,ip,
    p.bank.push mem sp slot⟩, .cons step (.nil _),keep,ch,?_⟩
  rw [sp,pushAddr,BitVec.toNat_sub_of_le off]
  change (stackPtr s).toNat-8+8 = (stackPtr s).toNat
  omega

theorem pushFrame {c : Region} (p : Frame s i (n+1) vs) (slice : c.found ServiceElf.image)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j) :
    ∃ t, Frame t j n (gpr s d::vs) ∧ Descent s t 1 := by
  obtain ⟨t,e⟩ := (p.site slice).pushReg p.bank.room j d len run exactly base bytes dest
  exact ⟨t,pushFrameStep p e.step e.ready e.rip e.keep e.sp e.slot e.mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
