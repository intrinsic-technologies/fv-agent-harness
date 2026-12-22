import Harness.Proofs.ProcessCorePath
import Harness.Proofs.Broker.PutBlock
import Harness.Proofs.Broker.Pop
import Harness.Proofs.Broker.Push

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller.Compiled
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary JobChannel.HTTPS.Agent
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {origin s t u : X86.State σ} {c code : Region} {i j n : Nat} {x : Word}

theorem record {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : Site c s i)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (step : stepTo s t) (raw : Encoding i bs) (access : Access i s)
    (flags : Covers (outgoing i) (incoming t.RIP))
    (target : bs = [0xc3] → (stackTop s).toNat < memoryLimit σ := by
      intro eq
      apply False.elim
      revert eq
      decide) : Step s t :=
  ⟨ToolsArgs.certifyAt i bs run exactly,h.rip,h.ready,h.part _ base bytes,ok,step,raw,access,target,flags⟩

structure Pushed (s t : X86.State σ) (j : Nat) (v : Word) : Prop extends Binary.Pushed s t j v where
  checked : Step s t

structure Restored (s t : X86.State σ) (d : Reg) (v : Word) : Prop extends Binary.Restored s t d v where
  checked : Step s t

structure Retired (s t : X86.State σ) : Prop extends Binary.Retired s t where
  checked : incoming t.RIP = 0 → Step s t

variable [DataModel σ]

structure PutByte (s t : X86.State σ) (j : Nat) (x : Word) (v : BitVec 8) : Prop
    extends Binary.PutByte s t j x v where
  checked : Step s t

structure PutBlock (s t : X86.State σ) (j : Nat) (x : Word) {n : Nat} (v : BitVec n) : Prop
    extends Binary.PutBlock s t j x v where
  checked : Step s t

theorem PutByte.recorded {v : BitVec 8} (w : PutByte s t j x v) (h : Cursor code origin s i)
    (range : (pcAt code.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt code.base).toNat + code.bytes.length := by decide) :
    Route code origin t :=
  h.encoded.join (.cons (by rw [Member,h.rip]; exact range) w.checked (.nil _))

theorem PutBlock.recorded {v : BitVec n} (w : PutBlock s t j x v) (h : Cursor code origin s i)
    (range : (pcAt code.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt code.base).toNat + code.bytes.length := by decide) :
    Route code origin t :=
  h.encoded.join (.cons (by rw [Member,h.rip]; exact range) w.checked (.nil _))

theorem pushReg {c : Region} (p : Site c s i) (room : DataWritable s (pushAddr s) 8)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (raw : Encoding i bs := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Flows i j := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers; kernel_rfl)
    (addrEq : operandAt i s = some (pushAddr s,8) := by kernel_rfl)
    (nonreturn : bs ≠ [0xc3] := by decide) :
    ∃ t, Pushed s t j (gpr s d) := by
  obtain ⟨t,h⟩ := p.pushReg room j d len run exactly base bytes dest
  exact ⟨t,h,record p run exactly ⟨p.rip,room⟩ base bytes h.step raw (Access.write room addrEq) (by rw [h.rip]; exact flow)
      (fun eq => (nonreturn eq).elim)⟩

theorem popReg {c : Region} (p : Site c s i) (room : DataReadable s (stackPtr s) 8)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (raw : Encoding i bs := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Flows i j := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers; kernel_rfl)
    (addrEq : operandAt i s = some (stackPtr s,8) := by kernel_rfl)
    (nonreturn : bs ≠ [0xc3] := by decide) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt j ∧ Restored s t d (stackTop s) := by
  obtain ⟨t,r,ip,h⟩ := p.popReg room j d len run exactly base bytes dest
  exact ⟨t,r,ip,h,record p run exactly ⟨p.rip,room⟩ base bytes h.step raw (Access.read room addrEq) (by rw [ip]; exact flow)
      (fun eq => (nonreturn eq).elim)⟩

theorem direct [StackModel σ] {c : Region} (p : Site c s i) (room : DataWritable s (pushAddr s) 8)
    (dest ret : Nat) (disp : BitVec 32)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take (encodeCallRel32 disp).length = encodeCallRel32 disp)
    (target : branchTarget (pcAt i) 5 (disp.signExtend 64) = pcAt dest)
    (addr : pcAt i + 5 = pcAt ret) (limit : (pcAt dest).toNat < 0x100100000)
    (raw : Encoding i (encodeCallRel32 disp) := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Flows i dest := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers; kernel_rfl)
    (addrEq : operandAt i s = some (pushAddr s,8) := by kernel_rfl) :
    ∃ t, Pushed s t dest (pcAt ret) := by
  obtain ⟨t,h⟩ := p.direct room dest ret disp base bytes target addr limit
  have low := Nat.lt_of_lt_of_le (target.symm ▸ limit) p.wide
  exact ⟨t,h,record p (call_rel32_effect_step_data (pcAt i) disp low)
    (call_rel32_effect_exact_data (pcAt i) disp low) ⟨p.rip,room⟩ base bytes h.step raw (Access.write room addrEq)
    (by rw [h.rip]; exact flow) (by
      intro eq
      have bad : some (0xe8 : UInt8) = some 0xc3 := congrArg List.head? eq
      exact False.elim ((by decide : some (0xe8 : UInt8) ≠ some 0xc3) bad))⟩

theorem ret [StackModel σ] (h : Site c s i) (read : DataReadable s (stackPtr s) 8)
    (target : (stackTop s).toNat < memoryLimit σ)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0xc3])
    (raw : Encoding i [0xc3] := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (addrEq : operandAt i s = some (stackPtr s,8) := by kernel_rfl) :
    ∃ t, Retired s t := by
  obtain ⟨t,r⟩ := Binary.ret h read target base bytes
  refine ⟨t,r,?_⟩
  intro dead
  exact record h (ret_effect_step_data (pcAt i)) (ret_effect_exact_data (pcAt i))
    ⟨⟨h.rip,read⟩,target⟩ base bytes r.step raw (Access.read read addrEq) (by rw [dead]; exact Covers.empty _)
    (fun _ => target)

theorem put {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : Site code s i) (j : Nat) {x : Word} (w : DataWritable s x 1) (v : BitVec 8)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt code.base + BitVec.ofNat 64 (i-code.base) = pcAt i)
    (bytes : (code.bytes.drop (i-code.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r)
    (raw : Encoding i bs := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Flows i j := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers; kernel_rfl)
    (addrEq : operandAt i s = some (x,1) := by kernel_rfl)
    (nonreturn : bs ≠ [0xc3] := by decide) :
    ∃ t, PutByte s t j x v := by
  obtain ⟨t,e⟩ := Binary.put h j w v run check ok base bytes mem dest keep
  exact ⟨t,e,record h run check ok base bytes e.next raw (Access.write w addrEq) (by rw [e.rip]; exact flow)
      (fun eq => (nonreturn eq).elim)⟩

theorem putBlock {bs : Bytes} {op : X86.State σ → X86Proofs.Effect} {pre : X86.State σ → Prop}
    (h : Site code s i) (j : Nat) (w : DataWritable s x (n/8)) (v : BitVec n)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt code.base + BitVec.ofNat 64 (i-code.base) = pcAt i)
    (bytes : (code.bytes.drop (i-code.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r)
    (raw : Encoding i bs := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Flows i j := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers; kernel_rfl)
    (addrEq : operandAt i s = some (x,n/8) := by kernel_rfl)
    (nonreturn : bs ≠ [0xc3] := by decide) :
    ∃ t, PutBlock s t j x v := by
  obtain ⟨t,e⟩ := Binary.putBlock h j w v run check ok base bytes mem dest keep
  exact ⟨t,e,record h run check ok base bytes e.next raw (Access.write w addrEq) (by rw [e.rip]; exact flow)
      (fun eq => (nonreturn eq).elim)⟩

end JobChannel.Controller.Compiled
