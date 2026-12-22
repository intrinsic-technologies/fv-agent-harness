import Harness.Proofs.ServiceDecodeQuoteSecond
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}
open _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult escapeByte encodeScalar stringLoop)
variable {b z : UInt8} {out tail left : Bytes} {fuel : Nat} {y : Word}

def lowSuffix (n : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | b::ys => if b = 117 then lowResult n ys else none

def pairSuffix (n : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | b::ys => if b = 92 then lowSuffix n ys else none

omit [Bindings] in
theorem rawAt_eq (h : k+xs.length ≤ 4194304) :
    (rawAt k == rawAt (k+xs.length)) = decide (xs = []) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,rawAt_nat (by omega),
    rawAt_nat h,← List.length_eq_zero_iff]
  omega

variable [Separate σ]

theorem HighAt.consume (p : HighAt s t pc i k (b::xs) out n)
    (w : PutBlock t u j (gpr s 7+8) (rawAt (k+1))) :
    HighAt s u j i (k+1) xs out n := by
  exact ⟨⟨(p.toQuoteAt.consume w).1,by rw [w.regs]; exact p.cur,
    by rw [w.regs]; exact p.dst,by rw [w.regs]; exact p.zero⟩,
    by have := p.space; omega,p.high,by rw [dword,w.regs]; exact p.unit,
    by rw [w.regs]; exact p.ptr⟩

variable [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
