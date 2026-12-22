import Kernel.Proofs.NicBarStep
import Kernel.Proofs.Certificate

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def VerifiedStore (op : Form) : Prop :=
  ∀ [_inst : Bindings] (s : BusCpu), CpuInput s → s.CR3 = 0x1a00000 →
    BootPT.Ready s.external.ram → UcWalk.Slots s.external.ram → Backed s.external.ram →
    Encoded s.RIP op.bytes → op.guard (project s) →
    ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = record op.bytes.length .store (fun _ => false) (eraseBus s) ∧
      Realizes s t (op.eval (project s) (sampleAt s op.bytes.length 0))

inductive Source
  | imm (v : BitVec 32)
  | reg (r : BitVec 3)

def Source.value (src : Source) (x : View) : BitVec 32 :=
  match src with
  | .imm v => v
  | .reg r => (x.reg (gprNumber 0 0 r)).setWidth 32

def prefixes (ext : Bool) : List UInt8 := if ext then [0x41] else []

def encoding (ext : Bool) (am : AddrMode) (src : Source) : List UInt8 :=
  prefixes ext ++ match src with
    | .imm v => 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
    | .reg r => 0x89 :: am.modrm r :: am.tail

def operation (ext : Bool) (am : AddrMode) (src : Source) : Form where
  bytes := encoding ext am src
  book := record (encoding ext am src).length .store (fun _ => false)
  guard x := Word (x.ea am (encoding ext am src).length)
  eval x _ :=
    let k := (encoding ext am src).length
    ⟨x.pc + BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (src.value x)⟩

private theorem scan (ext : Bool) : ∀ p ∈ prefixes ext, ScanPrefix p := by
  cases ext
  · simp [prefixes]
  · simp only [prefixes,ite_true,List.mem_singleton]
    intro p eq
    subst p
    exact RexPrefix.scanPrefix (by unfold RexPrefix; decide)

private theorem context (s : BusCpu) (ext : Bool) (am : AddrMode)
    (hx : am.rexX = 0) (hb : am.rexB = if ext then 1 else 0) :
    AddrContext (scanContext s.DS (PrefixSegments.ofState s) (prefixes ext)) am := by
  cases ext
  · exact AddrContext.legacy _ _ hx hb
  · exact AddrContext.rex s.DS 0x41 am hx.symm hb.symm

theorem verified (ext : Bool) (am : AddrMode) (src : Source) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = if ext then 1 else 0) :
    VerifiedStore (operation ext am src) := by
  intro inst s cpu root boot slots backed enc g
  have hc := context s ext am hx hb
  have size : (scanContext s.DS (PrefixSegments.ofState s) (prefixes ext)).operand_size = 32 :=
    by cases ext <;> rfl
  have addr : (scanContext s.DS (PrefixSegments.ofState s) (prefixes ext)).address_size = 64 :=
    by cases ext <;> rfl
  have rex2 : (scanContext s.DS (PrefixSegments.ofState s) (prefixes ext)).rex2_prefix_present = false :=
    by cases ext <;> rfl
  have lock : (scanContext s.DS (PrefixSegments.ofState s) (prefixes ext)).lock_prefix_present = false :=
    by cases ext <;> rfl
  have au (k : Nat) (guard : Word ((project s).ea am k)) :
      Access s.CR3 s.external.ram (segAddr (scanContext s.DS (PrefixSegments.ofState s)
        (prefixes ext)) (am.addrAt s k)) := by
    rw [segAddr_of_not hc.seg,effective]
    exact ⟨root,boot,slots,backed,guard⟩
  have low := enc.low
  change Word ((project s).ea am (encoding ext am src).length) at g
  change s.RIP.toNat + (encoding ext am src).length ≤ _ at low
  cases src with
  | reg r =>
    let k := (prefixes ext).length + 2 + am.tail.length
    have len : (encoding ext am (.reg r)).length = k := by simp [encoding,k]; omega
    rw [len] at low g
    have step := IRQ.Library.Kernel.Proofs.Direct.NicBar.registerStep s cpu.armed (prefixes ext)
      (scan ext) (by cases ext <;> decide) size addr rex2 lock r am hv hc.toSeg
      (encodedAt cpu enc) low (au _ g)
    have hi : (scanContext s.DS (PrefixSegments.ofState s) (prefixes ext)).rex_r4 = 0 :=
      by cases ext <;> rfl
    have lo : (scanContext s.DS (PrefixSegments.ofState s) (prefixes ext)).rex_r3 = 0 :=
      by cases ext <;> rfl
    simp only [hi,lo,segAddr_of_not hc.seg] at step
    simp only [operation,len]
    refine ⟨_,step,rfl,rfl,advancePC cpu.armed.ready _,rfl,rfl,?_,.memory "store"⟩
    rw [afterStep_store_external]
    change memStore s.external (am.addrAt s k) (Source.value (.reg r) (project s)) = _
    rw [effective]
    rfl
  | imm v =>
    let k := (prefixes ext).length + 6 + am.tail.length
    have len : (encoding ext am (.imm v)).length = k := by simp [encoding,k]; omega
    rw [len] at low g
    have step := IRQ.Library.Kernel.Proofs.Direct.NicBar.immediateStep s cpu.armed (prefixes ext)
      (scan ext) (by cases ext <;> decide) size addr rex2 lock am hv hc.toSeg v
      (encodedAt cpu enc) low (au _ g)
    simp only [segAddr_of_not hc.seg] at step
    simp only [operation,len]
    refine ⟨_,step,rfl,rfl,advancePC cpu.armed.ready _,rfl,rfl,?_,.memory "store"⟩
    rw [afterStep_store_external,effective]
    simp only [movSpec,BitVec.signExtend_eq]
    rfl

structure StoreSite (pc : Addr) (ext : Bool) (am : AddrMode) (src : Source) : Prop where
  checked : VerifiedStore (operation ext am src)
  bytes : Encoded pc (encoding ext am src)

end Kernel.Proofs.Direct.NicBar
