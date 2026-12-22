import Harness.Proofs.RamfsResolveOps
import Harness.Proofs.HybridCopySpan

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}

open Channel RamfsPath
variable {dst value : Word}

theorem Context.charPages (ctx : Context r k root who buf n false pa) :
    CharPages (r.state k).cpu.external who buf n := by
  refine ⟨ctx.words,?_,?_⟩
  · intro i hi _
    rw [ctx.span.advance (Nat.le_of_lt hi)]
    exact ctx.span.table i hi
  · intro i hi x e
    rw [translateChar,ctx.span.advance (Nat.le_of_lt hi),ctx.span.leaf i hi] at e
    rw [←Option.some.inj e]
    exact ⟨(ctx.span.bounds hi).1,(ctx.span.bounds hi).2,ctx.resident i hi⟩

theorem Span.char (a : Span mem who buf n false pa) (lt : i < n) :
    userChar mem who (buf + num i) = some (memLoad mem (bytes pa i) 8) := by
  rw [userChar,translateChar,a.advance (Nat.le_of_lt lt),a.leaf i lt]
  rfl

def CopiedChars (m m' : Ram) (pa dst : Word) (count : Nat) : Prop :=
  ∀ j < count, memLoad m (bytes pa j) 8 ≠ 0 ∧
    memLoad m' (dst + num j) 8 = memLoad m (bytes pa j) 8

theorem Span.prefix (a : Span mem who buf n false pa) (le : i ≤ n)
    (pre : RamfsPath.Prefix mem mem' who buf dst i) : CopiedChars mem mem' pa dst i := by
  intro j hj
  obtain ⟨b,eq,nz,copied⟩ := pre j hj
  rw [a.char (Nat.lt_of_lt_of_le hj le)] at eq
  rw [Option.some.inj eq]
  exact ⟨nz,copied⟩

inductive StringOutcome (m m' : Ram) (pa dst : Word) (n : Nat) : Nat → Word → Prop
  | done {i : Nat} : i < n → CopiedChars m m' pa dst i →
      memLoad m (bytes pa i) 8 = 0 → memLoad m' (dst + num i) 8 = 0 →
      StringOutcome m m' pa dst n (i+1) (num i)
  | exhausted : CopiedChars m m' pa dst n → StringOutcome m m' pa dst n n einval

theorem Span.stringOutcome (a : Span mem who buf n false pa)
    (reply : StringReply mem mem' who buf dst n i value) :
    StringOutcome mem mem' pa dst n i value := by
  cases reply with
  | done hi pre term written =>
    rw [a.char hi] at term
    exact .done hi (a.prefix (Nat.le_of_lt hi) pre) (Option.some.inj term) written
  | fault hi _ missing =>
    rw [a.char hi] at missing
    cases missing
  | exhausted pre => exact .exhausted (a.prefix (Nat.le_refl _) pre)

theorem copy_str_from_user (o : Ordinary r)
    (a : AtCall r k root 0x205db0 ret sp (Roles.procAddr who) dst buf (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 9)
    (ctx : Context r k root who buf n false pa)
    (dest : CharBuffer (r.state k).cpu.external dst n) :
    ∃ l count, count ≤ n ∧
      SyscallResult r k l root ret sp (reg (stage r l) 0) (StrMask sp dst count) ∧
      StringOutcome (r.state k).cpu.external (r.state l).cpu.external pa dst n count
        (reg (stage r l) 0) := by
  obtain ⟨l,count,le,ret,bytes⟩ :=
    RamfsPath.copy_str_from_user o a low room ctx.map ctx.charPages dest
  exact ⟨l,count,le,ret,ctx.span.stringOutcome bytes⟩

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
