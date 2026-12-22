import Harness.Proofs.Broker.Ret
import X86Proofs.Instructions.Pop.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable {img : ByteArray} {i j n k : Nat} {vs : List Word} {v : Word} {d : Reg}

structure Ascent (s t : X86.State σ) (n : Nat) : Prop where
  path : Walk s t
  mem : t.external = s.external
  rsp : stackPtr t = stackPtr s + BitVec.ofNat 64 (8*n)

omit [MemoryModel σ] in
theorem Ascent.add (a : Ascent s t n) (b : Ascent t u k) : Ascent s u (n+k) :=
  ⟨a.path.join b.path,b.mem.trans a.mem,by
    rw [b.rsp,a.rsp,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]⟩

structure Restored (s t : X86.State σ) (d : Reg) (v : Word) : Prop extends Ascent s t 1 where
  step : stepTo s t
  set : gpr t d = v
  keep : Keep s t [4,d]

variable [DataModel σ]

theorem Position.pop (p : Position img s i n (v::vs)) (r : ReadyToStep t)
    (ip : t.RIP = pcAt j) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s + 8) : Position img t j 0 vs := by
  refine ⟨p.file,?_,p.wide,r,ip,p.bank.pop sp (.still (lo := 0) mem) (Nat.zero_le _)⟩
  intro x lt
  rw [mem]
  exact p.mapped x lt

theorem Site.popReg {c : Region} (p : Site c s i) (room : DataReadable s (stackPtr s) 8)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt j ∧ Restored s t d (stackTop s) := by
  have code := p.part _ base bytes
  have pre : DataPopPre (pcAt i) s := ⟨p.rip,room⟩
  obtain ⟨t,step,r,e⟩ := run s p.ready code pre
  have m : t.external = s.external := exactly s p.ready code pre t step
  have val : gpr t d = stackTop s := e.writes.1
  refine ⟨t,r,e.rip.trans dest,⟨⟨walk_one step,m,e.writes.2⟩,
    step,val,?_⟩⟩
  intro k ok
  exact e.agrees.agree (.reg k) (by
    change _ ∉ [Component.reg d,.reg 4,.rip]
    simp at ok ⊢; exact ⟨ok.2,ok.1⟩) rfl

theorem popReg {c : Region} (p : Position img s i n (v::vs)) (slice : c.found img)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j) :
    ∃ t, Position img t j 0 vs ∧ Restored s t d v := by
  obtain ⟨t,ready,ip,h⟩ :=
    (p.site slice).popReg p.bank.used.1 j d len run exactly base bytes dest
  rw [p.bank.top] at h
  exact ⟨t,p.pop ready ip h.mem h.rsp,h⟩

end Binary

end JobChannel.Broker.Linked
