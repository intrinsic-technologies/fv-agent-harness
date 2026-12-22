import Harness.Proofs.ServiceHistoryRepMove

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

inductive Routine
  | send
  | receive

def Routine.depth : Routine → Nat
  | .send => 320
  | .receive => 2304

def Routine.slots : Routine → Nat
  | .send => 15
  | .receive => 13

def Routine.limit : Routine → Nat
  | .send => 0x1008a7744
  | .receive => 0x100de79a4

def Routine.input : Routine → Word
  | .send => 0x100de7db0
  | .receive => 0x100fe7db0

def Routine.capacity : Routine → Nat
  | .send => 0x200000
  | .receive => 0x400000

def Routine.output : Routine → Word
  | .send => providerPtr
  | .receive => batchPtr

def Routine.outCap : Routine → Nat
  | .send => 0x400000
  | .receive => 0x100000

def Routine.pointer (r : Routine) (bs : Bytes) := if bs = [] then (0 : Word) else r.output

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes}

structure Entry (r : Routine) (s : X86.State σ) (h : History.State) (bs : Bytes) : Prop where
  start : Start s
  depth : Space s r.depth
  ro : Constants s.external
  tools : Tools s.external
  rep : Rep s.external h
  ptr : gpr s 7 = r.input
  len : dword s 6 = word32 bs.length
  size : bs.length < 2^32
  data : bs.length ≤ r.capacity → Resident s.external r.input bs

def Footprint (r : Routine) (s : X86.State σ) (j : Nat) :=
  Below s r.depth j ∨ (0x100166694 ≤ j ∧ j < r.limit)

structure Body (r : Routine) (s t : X86.State σ) (v : History.State × Bytes) : Prop where
  back : Back s t (r.pointer v.2) (word v.2.length)
  delta : Delta s.external t.external (Footprint r s)
  rep : Rep t.external v.1
  data : Resident t.external r.output v.2
  size : v.2.length ≤ r.outCap
  sentinel : memLoad s.external 0x1008a7750 32 = 0 → memLoad t.external 0x1008a7750 32 = 0

def Returns (r : Routine) (s : X86.State σ) (v : History.State × Bytes) := ∃ t, Body r s t v

omit [Bindings] in
theorem Routine.bounds (r : Routine) :
    r.limit ≤ 0x100de79a4 ∧ 0x1008a7744 ≤ r.limit ∧
    13 ≤ r.slots ∧ r.slots ≤ 15 ∧ 320 ≤ r.depth := by cases r <;> decide

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Footprint.disjoint (room : Space s r.depth) (f : Footprint r s j) :
    ¬ Sensitive j ∧ j < (stackPtr s).toNat ∧ (j < 0x100de79a4 ∨ 0x103ef1000 ≤ j) ∧
    0x100166694 ≤ j := by
  have := r.bounds
  unfold Space at room
  unfold Footprint Below at f
  unfold Sensitive
  omega

theorem Body.privateData (done : Body r s t v) (room : Space s r.depth)
    (p : Word) (key : Sensitive p.toNat) :
    PhysicalMemory.read t.external p = PhysicalMemory.read s.external p :=
  done.delta.keep _ (fun f => (Footprint.disjoint room f).1 key)

theorem Body.ro (done : Body r s t v) (args : Entry r s state bs) : Constants t.external := by
  apply args.ro.move done.delta
  intro j _ hi f
  have := (Footprint.disjoint args.depth f).2.2.2
  omega

theorem Body.tools (done : Body r s t v) (args : Entry r s state bs) : Tools t.external := by
  apply args.tools.move done.delta
  intro j _ hi f
  have := (Footprint.disjoint args.depth f).2.2.2
  omega

theorem Body.pointer (done : Body r s t v) (ok : v.2 ≠ []) :
    gpr t 0 = r.output := done.back.value.trans (ite_eq_right ok)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
