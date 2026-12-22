import Harness.Proofs.Transfer.Memory

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

inductive Signal where
  | park
  | reply (v : Word)
  deriving DecidableEq, Repr

def Signal.outcome : Signal → Outcome
  | .park => .park
  | .reply v => .returned v.toInt

variable [DataModel σ]

structure Request (origin : X86.State σ) (p : Pipe) (a : Word) (s : X86.State σ)
    (d b : Bytes) : Prop where
  trap : Trap p s (bump a d.length) b
  opcode : CodeIn (codeRange s.RIP [0x0f,0x05]) s
  admitted : Isolation.gate 2 (gpr s 0).toNat (gpr s 7).toNat (gpr s 2).toNat = true
  frame : Frame origin s
  content : Content p s.external a d b
  offer : p.writes = true → Resident s.external (gpr s 6) (b.take (gpr s 2).toNat)

variable {origin : X86.State σ} {p : Pipe} {a : Word} {d b : Bytes} {rs : List Signal}

theorem request (h : Trap p s (bump a d.length) b) (f : Frame origin s)
    (c : Content p s.external a d b) : Request origin p a s d b := by
  refine ⟨h,h.opcode,h.allowed,f,c,fun w => ?_⟩
  rw [h.regs.buf]
  exact (c.source w).take _

inductive Script (block : X86.State σ → X86.State σ → Nat → Prop) (origin : X86.State σ) (p : Pipe) (a : Word) :
    X86.State σ → Bytes → Bytes → List Signal → Transfer → Prop where
  | user {s t : X86.State σ} {d b : Bytes} {rs : List Signal} {out : Transfer} {n : Nat} (steps : block s t n) (next : Script block origin p a t d b rs out) :
      Script block origin p a s d b rs out
  | complete {s : X86.State σ} {d : Bytes} {rs : List Signal} (exit : Returned origin s 0) (data : Resident s.external a d) :
      Script block origin p a s d [] rs ⟨[],[],.complete,rs.map Signal.outcome⟩
  | failed {s : X86.State σ} {d b : Bytes} {rs : List Signal} (exit : Returned origin s 2) (data : Resident s.external a d) :
      Script block origin p a s d b rs ⟨[],b,.failed,rs.map Signal.outcome⟩
  | waiting {s : X86.State σ} {d b : Bytes} (call : Request origin p a s d b) :
      Script block origin p a s d b [] ⟨[],b,.waiting,[]⟩
  | park {s : X86.State σ} {d b : Bytes} {rs : List Signal} {out : Transfer} (call : Request origin p a s d b)
      (next : Script block origin p a s d b rs out) :
      Script block origin p a s d b (.park :: rs) out
  | reply {s : X86.State σ} {d b : Bytes} {rs : List Signal} {out : Transfer}
      {v : Word} {n : Nat} (call : Request origin p a s d b)
      (amount : n = delta v b)
      (next : ∀ t, Reply origin p a d.length b.length s t v (b.take n) →
        Script block origin p a t (d ++ b.take n) (b.drop n) rs out) :
      Script block origin p a s d b (.reply v :: rs) { out with sent := b.take n ++ out.sent }

abbrev Runs (origin : X86.State σ) := Script Path origin

structure Scoped (origin s t : X86.State σ) (n : Nat) : Prop where
  path : Path s t n
  effect : t.external = s.external ∨
    (s = origin ∧ t.external = memStore s.external (pushAddr s) (gpr s 5))

abbrev Checked (origin : X86.State σ) := Script (Scoped origin) origin

theorem Checked.plain {out : Transfer} (h : Checked origin p a s d b rs out) :
    Runs origin p a s d b rs out := by
  induction h with
  | user block _ ih => exact .user block.path ih
  | complete exit data => exact .complete exit data
  | failed exit data => exact .failed exit data
  | waiting call => exact .waiting call
  | park call _ ih => exact .park call ih
  | reply call amount _ ih => exact .reply call amount ih

end JobChannel.CoreTransfer
