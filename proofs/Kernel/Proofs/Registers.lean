import Kernel.Proofs.LocalForms

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {n : Nat}

private theorem fullWidth (hn : n = 64 ∨ n = 32) (v : BitVec n) (old : Addr) :
    mergeGPR n v old = v.setWidth 64 := by
  rcases hn with rfl | rfl
  · rw [mergeGPR_64]; simp
  · rfl

def assign (bs : List UInt8) (r : BitVec 5) (f : View → BitVec n) : Form where
  bytes := bs
  book := record bs.length .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc + BitVec.ofNat 64 bs.length, x.put r ((f x).setWidth 64), x.flags, .none⟩

theorem assign_ok {bs : List UInt8} {r : BitVec 5} {f : View → BitVec n}
    (hn : n = 64 ∨ n = 32)
    (step : ∀ [Bindings] (s : BusCpu), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit Uart.Bus →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeResult t (.reg r) (f (project s)) (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (assign bs r f) := by
  intro inst _ _ s h _ hc _
  refine ⟨trivial,_,step s h.armed (encodedAt h hc) hc.low,rfl,rfl,advancePC h.armed.ready _,
    ?_,rfl,rfl,.same⟩
  change Vector.set s.GPR (gprIndex r) (mergeGPR n (f (project s)) s.GPR[gprIndex r]) = _
  rw [fullWidth hn]; rfl

def alu (bs : List UInt8) (r : BitVec 5) (bits : Nat)
    (f : View → Runtime.Oracle → BitVec n × StatusFlags) : Form where
  bytes := bs
  book := record bs.length (.bits bits) (fun _ => false)
  guard := noGuard
  eval x q :=
    let out := f x q.oracle
    ⟨x.pc + BitVec.ofNat 64 bs.length,x.put r (out.1.setWidth 64),out.2.store x.flags,.none⟩

theorem alu_ok {bs : List UInt8} {r : BitVec 5} {bits : Nat}
    {f : View → Runtime.Oracle → BitVec n × StatusFlags}
    (hn : n = 64 ∨ n = 32)
    (step : ∀ [Bindings] (s : BusCpu), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit Uart.Bus →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeOutputs t (.reg r) (f (project t) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (alu bs r bits f) := by
  intro inst _ _ s h _ hc _
  refine ⟨trivial,_,step s h.armed (encodedAt h hc) hc.low,rfl,
    fixedPart_afterStep_writeOutputs s bs.length r (fun t => f (project t) t.oracle) bits _,
    advancePC h.armed.ready _,?_,rfl,rfl,.same⟩
  let q := oracleSkip s.oracle (464 * (bs.length + 1))
  change Vector.set s.GPR (gprIndex r) (mergeGPR n (f (project s) q).1 s.GPR[gprIndex r]) = _
  rw [fullWidth hn]; rfl

theorem aluInput_ok {bs : List UInt8} {r : BitVec 5} {bits : Nat}
    {f : View → Runtime.Oracle → BitVec n × StatusFlags}
    (hn : n = 64 ∨ n = 32)
    (step : ∀ [Bindings] (s : BusCpu), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit Uart.Bus →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeOutputs t (.reg r) (f (project s) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (alu bs r bits f) := by
  intro inst _ _ s h _ hc _
  refine ⟨trivial,_,step s h.armed (encodedAt h hc) hc.low,rfl,
    fixedPart_afterStep_writeOutputs s bs.length r (fun t => f (project s) t.oracle) bits _,
    advancePC h.armed.ready _,?_,rfl,rfl,.same⟩
  let q := oracleSkip s.oracle (464 * (bs.length + 1))
  change Vector.set s.GPR (gprIndex r) (mergeGPR n (f (project s) q).1 s.GPR[gprIndex r]) = _
  rw [fullWidth hn]; rfl

def flagOp (bs : List UInt8) (bits : Nat) (f : View → Runtime.Oracle → StatusFlags) :
    Form where
  bytes := bs
  book := record bs.length (.bits bits) (fun _ => false)
  guard := noGuard
  eval x q :=
    ⟨x.pc + BitVec.ofNat 64 bs.length,x.regs,(f x q.oracle).store x.flags,.none⟩

theorem flagOp_ok {bs : List UInt8} {bits : Nat} {f : View → Runtime.Oracle → StatusFlags}
    (step : ∀ [Bindings] (s : BusCpu), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit Uart.Bus →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeFlagsOutputs t (f (project t) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (flagOp bs bits f) := by
  intro inst _ _ s h _ hc _
  exact ⟨trivial,_,step s h.armed (encodedAt h hc) hc.low,rfl,
    fixedPart_afterStep_writeFlagsOutputs s bs.length (fun t => f (project t) t.oracle) bits _,
    advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

end Kernel.Proofs.Direct.Form
