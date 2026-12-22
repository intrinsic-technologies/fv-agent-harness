import Kernel.Spec.Guarantees.NmiFrame
import Kernel.Spec.Guarantees.Transport

/-!
From the symbol table of the pinned image, never inlined: `copy_to_user` at `rxCopyEntryPc`
(`0x205b90`), `copy_from_user` at `copyFromUserPc` (`0x205970`), `copy_str_from_user` at
`copyStrFromUserPc` (`0x205db0`), and `do_syscall` at `blockedRetryPc` (`0x208280`, entered once
per dispatch, both for a fresh call and for the retry of a parked call).

Not claimed:
- Which bytes are copied, where they came from, or whether leftovers of an earlier system call
  are among them. This is not a secrecy or correctness statement.
- Whose memory a copy from a program reads. `copyIn` does not look at the process argument.
- Anything about pipes, files, or what one program can pass to another.
- Stores outside the three routines: loading the program image in `exec` (its argument copy goes
  through `copy_to_user` and is covered), clearing a page, copying pages in `fork`, or updating
  the kernel's own tables.
- What the 256-byte stack window holds. In the pinned kernel `readv`, `writev` and `poll` keep a
  256-byte array exactly there. `exec` copies a fixed 8 bytes to 32 bytes into the window, where
  the rest holds saved registers and return addresses, kept safe only by the fixed length. These
  facts are read from the disassembly (calls at `0x2028fa`, `0x2029fa`, `0x2086c6`, `0x201a00`,
  `0x201b0f`) and are not stated in Lean.
- Which of the five transfer buffers a given call uses.
-/

set_option autoImplicit false

namespace Kernel.Spec.Guarantees

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Statement

namespace UserCopy

open Transport

def dispatched (lm : KernelLinkMap) (s : TraceStates) (d k : Nat) (i : Fin 16) : Prop :=
  d ≤ k ∧ (s d).cpu.CPL = 0 ∧ (s d).cpu.RIP = lm.blockedRetryPc ∧
  regRdi (s d).cpu = proc lm i ∧
  ∀ t, d < t → t ≤ k → (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP ≠ lm.blockedRetryPc

/-- A non-maskable interrupt taken inside the call does not end it. -/
def insideCall (s : TraceStates) (c t : Nat) : Prop :=
  c ≤ t ∧ ∀ r, c ≤ r → r ≤ t →
    (s r).cpu.CPL = 0 ∧
    (c < r → (regRsp (s r).cpu).toNat ≠ (regRsp (s c).cpu).toNat + 8)

def kernelStack (L : LayoutConfig) : PhysRange :=
  ⟨L.bootTables.base + 0x20000#64, 0x20000⟩

/-- The return address and everything the caller owns lie at or above the entry stack pointer. -/
def scratch (prof : InterruptProfile) (s : TraceStates) (c : Nat) (p : BitVec 64) : Prop :=
  ((kernelStack c6iMetalLayout).contains p ∧ p.toNat < (regRsp (s c).cpu).toNat) ∨
  prof.nmiStack.contains p

/-- `kbuf` (data of `read`, `write`, `getrandom` and directory listings), `exec_strbuf`, `path_a`,
`path_b`, and transmit buffer 0, the only transmit buffer the kernel uses. -/
def transferBuffers (lm : KernelLinkMap) : List PhysRange :=
  [⟨lm.bounceBufAddr, lm.bounceBufSize⟩,
   ⟨lm.execStrBufAddr, lm.execStrBufSize⟩,
   ⟨lm.pathBufAAddr, lm.pathBufSize⟩,
   ⟨lm.pathBufBAddr, lm.pathBufSize⟩,
   ⟨BitVec.ofNat 64 enaTxBufBase, 2048⟩]

def stackWindow : Nat := 256

/-- `copy_to_user(proc, user_va, kernel_src, len)` takes `rdi`, `rsi`, `rdx`, `rcx`. -/
def copyOut (lm : KernelLinkMap) (prof : InterruptProfile) (s : TraceStates) (k : Nat)
    (stores : Nat → List (BitVec 64 × UInt8)) (covered : Nat → Prop) : Prop :=
  let c := (s k).cpu
  c.CPL = 0 → c.RIP = lm.rxCopyEntryPc →
    ∃ i : Fin 16, regRdi c = proc lm i ∧ (∃ d, dispatched lm s d k i) ∧
      ∀ t, insideCall s k t → covered (t + 1) →
        ∀ p v, (p, v) ∈ stores t →
          scratch prof s k p ∨
          ∃ off < (regRcx c).toNat,
            userByteAddress c.external i ((regRsi c).toNat + off) true p

/-- `copy_from_user(proc, kernel_dst, user_va, len)` and
`copy_str_from_user(proc, kernel_dst, user_va, max)` take `rdi`, `rsi`, `rdx`, `rcx`. The caller
keeps its own data in the stack window; which of it is the intended destination is not stated. -/
def copyIn (lm : KernelLinkMap) (prof : InterruptProfile) (s : TraceStates) (k : Nat)
    (stores : Nat → List (BitVec 64 × UInt8)) (covered : Nat → Prop) : Prop :=
  let c := (s k).cpu
  c.CPL = 0 → (c.RIP = lm.copyFromUserPc ∨ c.RIP = lm.copyStrFromUserPc) →
    ∀ t, insideCall s k t → covered (t + 1) →
      ∀ p v, (p, v) ∈ stores t →
        scratch prof s k p ∨
        ((regRsi c).toNat ≤ p.toNat ∧ p.toNat < (regRsi c).toNat + (regRcx c).toNat ∧
          ((∃ r ∈ transferBuffers lm, r.contains p) ∨
           ((kernelStack c6iMetalLayout).contains p ∧ (regRsp c).toNat + 8 ≤ p.toNat ∧
            p.toNat < (regRsp c).toNat + 8 + stackWindow)))

end UserCopy

def UserCopyConfinement (art : KernelArtifact) (prof : InterruptProfile)
    (sig : SignalSchedule) : Prop :=
  let lm := KernelLinkMap.pinned
  art.layout = c6iMetalLayout ∧
  ∀ w env b, Booted art w env b →
    let s := traceWith env sig b
    let stores := fun n => storesAt env (steppedWith env sig b n)
    let covered := CoveredPrefix env sig b
    ∀ k, covered k → (∃ j ≤ k, (s j).cpu.CPL = 3) →
      UserCopy.copyOut lm prof s k stores covered ∧
      UserCopy.copyIn lm prof s k stores covered

end Kernel.Spec.Guarantees
