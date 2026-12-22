import Harness.Proofs.ServiceMainDispatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}

def Above (s t : X86.State σ) := ∀ x : Word, (stackPtr s).toNat ≤ x.toNat →
  PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Above.load (h : Above s t) (x : Word) (n : Nat)
    (lo : (stackPtr s).toNat ≤ x.toNat) (hi : x.toNat + n/8 ≤ 2^64) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  have addr := History.Machine.addr x i (by omega)
  unfold memByte
  exact congrArg (fun v : Option UInt8 => v.getD 0) (h (bump x i) (by omega))

theorem Above.ofChange {lo hi : Nat} (ch : Binary.Change s t lo hi)
    (bound : hi ≤ (stackPtr s).toNat) : Above s t :=
  fun x lt => ch.other x (.inr (Nat.le_trans bound lt))

theorem Context.keepLocal (c : Context root s key book) (bp : gpr t 5 = gpr s 5)
    (same : Above s t) (n d : Nat) (fit : 40+n/8 ≤ d ∧ d ≤ 80) :
    memLoad t.external (gpr t 5 + -BitVec.ofNat 64 d) n =
    memLoad s.external (gpr s 5 + -BitVec.ofNat 64 d) n := by
  have addr := c.address fit.2
  have high := c.stack
  rw [bp]
  exact same.load _ _ (by omega) (by omega)

structure Locals (s : X86.State σ) (key : Option Bytes) (loop : Main.Loop) : Prop where
  bound : Bound loop
  credit : (budget s).toNat = loop.remaining
  time : (began s).toNat = loop.began
  turn : ((turns s).setWidth 32).toNat = loop.turn
  unavailable : flag s = flagByte (blocked key loop.began)

theorem Locals.move (h : Locals s key loop)
    (c : Context root s key book) (bp : gpr t 5 = gpr s 5) (same : Above s t) :
    Locals t key loop :=
  ⟨h.bound,by rw [budget,c.keepLocal bp same 32 52 (by decide)]; exact h.credit,
    by rw [began,c.keepLocal bp same 64 64 (by decide)]; exact h.time,
    by rw [turns,c.keepLocal bp same 64 72 (by decide)]; exact h.turn,
    by rw [flag,c.keepLocal bp same 8 41 (by decide)]; exact h.unavailable⟩

structure Request (root s : X86.State σ) (key : Option Bytes) (loop : Main.Loop) (xs : Bytes) :
    Prop where
  ctx : Context root s key loop.history
  locals : Locals s key loop
  query : gpr s 15 = 0x100de7db0
  len : (dword s 12).toNat = xs.length
  range : 0 < xs.length ∧ xs.length ≤ 0x200000
  data : Resident s.external 0x100de7db0 xs
  cap : dword s 14 = 4096
  status : gpr s 13 = 1

theorem Request.path {regs : List Reg} (h : Request root s key loop xs) (p : Path s t i)
    (keep : Keep s t regs) (sp : 4 ∉ regs) (bp : 5 ∉ regs)
    (l : 12 ∉ regs) (r : 13 ∉ regs) (lim : 14 ∉ regs) (ptr : 15 ∉ regs) :
    Request root t key loop xs :=
  ⟨h.ctx.kept p keep sp bp,h.locals.move h.ctx (keep _ bp) (fun _ _ => by rw [p.mem]),
    (keep _ ptr).trans h.query,by rw [keep.dword _ l,h.len],h.range,
    by rw [p.mem]; exact h.data,(keep.dword _ lim).trans h.cap,(keep _ r).trans h.status⟩

end JobChannel.HTTPS.Agent.ServiceElf.Code
