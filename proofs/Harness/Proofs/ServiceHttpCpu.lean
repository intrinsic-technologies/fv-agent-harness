import Harness.Proofs.ServiceElfSteps
import Harness.Proofs.Broker.Push

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Instruction)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root : X86.State σ} {i j : Nat}

structure At (s : X86.State σ) (i : Nat) : Prop where
  mapped : Mapped ServiceElf.image s
  ready : ReadyToStep s
  wide : 0x100100000 ≤ memoryLimit σ
  ip : s.RIP = pcAt i

structure Path (root s : X86.State σ) (i : Nat) : Prop extends At s i where
  walk : Walk root s
  mem : s.external = root.external

theorem At.start (h : At s i) : Path s s i := ⟨h,⟨0,.nil s⟩,rfl⟩

theorem Path.join (h : Path root s i) (k : Path s t j) : Path root t j :=
  ⟨k.toAt, h.walk.join k.walk, k.mem.trans h.mem⟩

theorem Path.next (h : Path root s i) (step : stepTo s t) (ready : ReadyToStep t)
    (rip : t.RIP = pcAt j) (mem : t.external = s.external) : Path root t j := by
  refine ⟨⟨?_,ready,h.wide,rip⟩,h.walk.join (walk_one step),mem.trans h.mem⟩
  intro n lt
  rw [mem]
  exact h.mapped n lt

variable {op : Instruction σ}

theorem Path.edit (h : Path root s i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩]) :
    ∃ t, Path root t next ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next step r (e.rip.trans dst) m,written ?_ ?_⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem Path.plain (h : Path root s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = []) :
    ∃ t, Path root t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next step r (e.rip.trans dst) m,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

theorem Path.branch (h : Path root s i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = if cond s cc then pcAt yes else pcAt no)
    (put : (op.effect s).writes = []) :
    ∃ t, Path root t (if cond s cc then yes else no) ∧ gpr t = gpr s := by
  obtain ⟨t,p,g,_⟩ := h.plain (op := op) (if cond s cc then yes else no) pin pre
    (by rw [dst]; cases cond s cc <;> rfl) put
  exact ⟨t,p,g⟩

theorem At.site (h : At s i) {bs : Bytes} (pin : Slice ServiceElf.image i bs) :
    Binary.Site ⟨i,bs⟩ s i :=
  ⟨h.ready,h.ip,h.wide,ServiceElf.slice_code h.mapped pin⟩

variable [DataModel σ] [StackModel σ]

theorem At.call (h : At s i) (slot : DataWritable s (pushAddr s) 8)
    (dest ret : Nat) (disp : BitVec 32)
    (pin : Slice ServiceElf.image i (encodeCallRel32 disp))
    (target : branchTarget (pcAt i) 5 (disp.signExtend 64) = pcAt dest)
    (addr : pcAt i + 5 = pcAt ret) (limit : (pcAt dest).toNat < 0x100100000) :
    ∃ t, Pushed s t dest (pcAt ret) := by
  apply (h.site pin).direct slot dest ret disp _ _ target addr limit
  · change pcAt i + BitVec.ofNat 64 (i - i) = _
    rw [Nat.sub_self]
    exact BitVec.add_zero _
  · change ((encodeCallRel32 disp).drop (i-i)).take _ = _
    rw [Nat.sub_self, List.drop_zero, List.take_length]

theorem Path.call (h : Path root s i) (sp : gpr s 4 = gpr root 4)
    (slot : DataWritable root (pushAddr root) 8) (dest ret : Nat) (disp : BitVec 32)
    (pin : Slice ServiceElf.image i (encodeCallRel32 disp))
    (target : branchTarget (pcAt i) 5 (disp.signExtend 64) = pcAt dest)
    (addr : pcAt i + 5 = pcAt ret) (limit : (pcAt dest).toNat < 0x100100000) :
    ∃ t, Pushed s t dest (pcAt ret) := by
  have same : pushAddr s = pushAddr root :=
    congrArg (fun p : Word => p - 8) sp
  apply h.toAt.call _ dest ret disp pin target addr limit
  rw [same]
  exact slot.of_external_eq h.mem

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
