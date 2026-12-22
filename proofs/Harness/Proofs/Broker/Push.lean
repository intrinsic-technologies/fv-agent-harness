import Harness.Proofs.Broker.Position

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

variable {img : ByteArray} {i j n : Nat} {vs : List Word}
  {root : X86.State σ} {v : Word} [DataModel σ]

structure Descent (root s : X86.State σ) (words : Nat) : Prop where
  steps : Steps root s words
  saved : Keep root s [4]
  delta : Change root s floor (stackPtr root).toNat
  rsp : (stackPtr s).toNat + 8 * words = (stackPtr root).toNat

theorem Descent.path (d : Descent s t n) : Walk s t := ⟨n,d.steps⟩

theorem Descent.single (d : Descent s t 1) : stepTo s t := by
  cases d.steps with
  | cons step last => cases last; exact step

theorem Descent.add {n k : Nat} (a : Descent root s n) (b : Descent s t k) :
    Descent root t (n+k) := by
  have atA := a.rsp
  have atB := b.rsp
  exact ⟨by rw [Nat.add_comm]; exact Steps.append a.steps b.steps,fun j ok => (b.saved j ok).trans (a.saved j ok),
    a.delta.then (b.delta.expand (Nat.le_refl _) (by omega)),by omega⟩

variable [Separate σ]

theorem pushed (p : Position img s i (n+1) vs)
    (step : stepTo s t) (ready : ReadyToStep t) (ip : t.RIP = pcAt j)
    (keep : Keep s t [4]) (sp : stackPtr t = pushAddr s)
    (slot : memLoad t.external (pushAddr s) 64 = v)
    (mem : t.external = memStore s.external (pushAddr s) v) :
    Position img t j n (v::vs) ∧ Descent s t 1 := by
  have ch := saved_change p.bank mem
  have low : floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have off : (8 : Word) ≤ stackPtr s := by change 8 ≤ (stackPtr s).toNat; omega
  refine ⟨⟨p.file,p.file.next p.mapped ch (by decide),p.wide,ready,ip,
    p.bank.push mem sp slot⟩, .cons step (.nil _),keep,ch,?_⟩
  rw [sp,pushAddr,BitVec.toNat_sub_of_le off]
  change (stackPtr s).toNat-8+8 = (stackPtr s).toNat
  omega

structure Pushed (s t : X86.State σ) (j : Nat) (v : Word) : Prop where
  step : stepTo s t
  ready : ReadyToStep t
  rip : t.RIP = pcAt j
  keep : Keep s t [4]
  sp : stackPtr t = pushAddr s
  slot : memLoad t.external (pushAddr s) 64 = v
  mem : t.external = memStore s.external (pushAddr s) v

omit [Separate σ] in
theorem Site.pushReg {c : Region} (p : Site c s i) (room : DataWritable s (pushAddr s) 8)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j) :
    ∃ t, Pushed s t j (gpr s d) := by
  have code := p.part _ base bytes
  have pre : DataPushPre (pcAt i) s := ⟨p.rip,room⟩
  obtain ⟨t,step,r,e⟩ := run s p.ready code pre
  have m := exactly s p.ready code pre t step
  rw [pushR64Effect,pushEffect_applyWrites_external] at m
  have keep : Keep s t [4] := fun j ne =>
    e.agrees.agree (.reg j) (by simp; simpa using ne) rfl
  exact ⟨t,step,r,e.rip.trans dest,keep,e.writes.1,e.writes.2,m⟩

theorem pushReg {c : Region} (p : Position img s i (n+1) vs) (slice : c.found img)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j) :
    ∃ t, Position img t j n (gpr s d::vs) ∧ Descent s t 1 := by
  obtain ⟨t,e⟩ := (p.site slice).pushReg p.bank.room j d len run exactly base bytes dest
  exact ⟨t,pushed p e.step e.ready e.rip e.keep e.sp e.slot e.mem⟩

variable [StackModel σ]

omit [Separate σ] in
theorem Site.direct {c : Region} (p : Site c s i) (room : DataWritable s (pushAddr s) 8)
    (dest ret : Nat) (disp : Word32)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take (encodeCallRel32 disp).length = encodeCallRel32 disp)
    (target : branchTarget (pcAt i) 5 (disp.signExtend 64) = pcAt dest)
    (addr : pcAt i + 5 = pcAt ret) (limit : (pcAt dest).toNat < 0x100100000) :
    ∃ t, Pushed s t dest (pcAt ret) := by
  have code := p.part _ base bytes
  have pre : DataPushPre (pcAt i) s := ⟨p.rip,room⟩
  have low := Nat.lt_of_lt_of_le (target.symm ▸ limit) p.wide
  obtain ⟨t,step,r,e⟩ := call_rel32_effect_step_data (pcAt i) disp low s p.ready code pre
  have m := call_rel32_effect_exact_data (pcAt i) disp low s p.ready code pre t step
  rw [callEffect,pushEffect_applyWrites_external] at m
  have keep : Keep s t [4] := fun j ne =>
    e.agrees.agree (.reg j) (by simp [callEffect]; simpa using ne) rfl
  have save : t.external = memStore s.external (pushAddr s) (pcAt ret) := by rw [← addr]; exact m
  exact ⟨t,step,r,e.rip.trans target,keep,e.writes.1,
    Eq.trans e.writes.2 addr,save⟩

theorem direct {c : Region} (p : Position img s i (n+1) vs) (slice : c.found img)
    (dest ret : Nat) (disp : Word32)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take (encodeCallRel32 disp).length = encodeCallRel32 disp)
    (target : branchTarget (pcAt i) 5 (disp.signExtend 64) = pcAt dest)
    (addr : pcAt i + 5 = pcAt ret) (limit : (pcAt dest).toNat < 0x100100000) :
    ∃ t, Position img t dest n (pcAt ret :: vs) ∧ Descent s t 1 := by
  obtain ⟨t,e⟩ := (p.site slice).direct p.bank.room dest ret disp base bytes target addr limit
  exact ⟨t,pushed p e.step e.ready e.rip e.keep e.sp e.slot e.mem⟩

end Binary

end JobChannel.Broker.Linked
