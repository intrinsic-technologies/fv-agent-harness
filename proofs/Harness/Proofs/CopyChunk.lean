import Harness.Proofs.CopyPages
import Harness.Proofs.CopyArguments

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

def chunk (buf : Word) (n : Nat) := min (4096-buf.toNat%4096) n

theorem chunkBounds (buf : Word) (pos : 0 < n) : 0 < chunk buf n ∧ chunk buf n ≤ n := by
  unfold chunk; omega

theorem pageRemainder (buf : Word) :
    4096 - num (buf.toNat%4096) = num (4096-buf.toNat%4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,num_small (by omega),num_small (by omega)]
  change (2^64 - _ + 4096) % 2^64 = _
  omega

theorem minimum (buf : Word) (n : Nat) (cap : n ≤ 4096) :
    (if !decide ((num (4096-buf.toNat%4096)).toNat < (num n).toNat) then num n
      else num (4096-buf.toNat%4096)) = num (chunk buf n) := by
  rw [num_small (by omega),num_small (by omega)]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,chunk]
  split <;> apply congrArg num <;> omega

variable {pa : Word}

theorem aliasAddress (x : Word) :
    (if x >>> 32 = 0 then x else x + 0xffff800000000000) = virtualAt x := by
  have test : x >>> 32 = 0 ↔ x.toNat < 2^32 := by
    rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change x.toNat / 2^32 = 0 ↔ _
    omega
  simp only [test,virtualAt,Direct.directOffset]

theorem chunkArgs (o : Ordinary r) (h : Reached r k root (atLoop d 0x205a0d))
    (phys : reg (stage r k) 12 = pa)
    (bx : reg (stage r k) (userReg d) = buf) (left : reg (stage r k) 3 = num n)
    (buffer : reg (stage r k) (bounceReg d) = hub) (cap : n ≤ 4096) :
    Block r k 14 root (atLoop d 0x205a47) [0,1,2,6,7,13] ∧
      reg (stage r (k+14)) 13 = num (chunk buf n) ∧ reg (stage r (k+14)) 2 = num (chunk buf n) ∧
      reg (stage r (k+14)) (if d then 7 else 6) = virtualAt pa ∧
      reg (stage r (k+14)) (if d then 6 else 7) = hub := by
  cases d
  · change reg (stage r k) 14 = buf at bx
    change reg (stage r k) 15 = hub at buffer
    have h1 := offsetFrom o (p := 0x205a0d) h b205a0d
    have h2 := op5af4 o (p := 0x205a10) h1.dest b205a10
    have h3 := op5b23 o (p := 0x205a15) h2.dest b205a15
    have h4 := op5b29 o (p := 0x205a1b) h3.dest b205a1b
    have avail : reg (stage r (k+4)) 13 = num (4096-buf.toNat%4096) := by
      rw [h4.val,h3.val,h3.other 0 (by decide),h2.val,lo,h1.val,trim32,lo,bx,offsetBits]
      exact pageRemainder buf
    obtain ⟨h5,f5⟩ := compareCount o (p := 0x205a1e) h4.dest b205a1e
    have h6 := chooseCount o (p := 0x205a21) h5.dest b205a21
    have selected : reg (stage r (k+6)) 13 = num (chunk buf n) := by
      rw [h6.val,cc,f5,condHolds_3,Refine.cmpSpec_CF,h5.regs,h5.regs,avail,
        h4.other 3 (by decide),h3.other 3 (by decide),h2.other 3 (by decide),h1.other 3 (by decide),left]
      exact minimum buf n cap
    have h7 := op5b33 o (p := 0x205a25) h6.dest b205a25
    obtain ⟨h8,f8⟩ := op5b36 o (p := 0x205a28) h7.dest b205a28
    obtain ⟨h9,f9⟩ := directBase o (p := 0x205a2c) h8.dest b205a2c
    obtain ⟨h10,f10⟩ := fromAlias o (p := 0x205a36) h9.dest b205a36
    obtain ⟨h11,f11⟩ := testAnswer o (p := 0x205a3a) h10.dest b205a3a
    have h12 := op5b4c o (p := 0x205a3d) h11.dest b205a3d
    have alias : reg (stage r (k+12)) 6 = virtualAt pa := by
      rw [h12.val,f11,h10.other 0 (by decide),h9.other 0 (by decide),h8.val,h7.val,
        h11.regs 6,h10.val,h9.val,BitVec.shiftLeft_zero,show ∀ w : Word, w + 0 = w from fun w => BitVec.add_zero w,
        h11.regs 12,h10.other 12 (by decide),h9.other 12 (by decide),h8.other 12 (by decide),h7.other 12 (by decide),h6.other 12 (by decide),h5.regs 12,h4.other 12 (by decide),h3.other 12 (by decide),h2.other 12 (by decide),h1.other 12 (by decide),phys]
      simpa only [decide_eq_true_eq] using aliasAddress pa
    have h13 := fromHub o (p := 0x205a41) h12.dest b205a41
    have h14 := op5b53 o (p := 0x205a44) h13.dest b205a44
    refine ⟨⟨((((h1.still.trans h2.still).trans (h3.still.trans h4.still)).trans ((h5.still.trans h6.still).trans h7.still)).trans (((h8.still.trans h9.still).trans (h10.still.trans h11.still)).trans ((h12.still.trans h13.still).trans h14.still))),h14.dest,?_⟩,?_,?_,?_,?_⟩
    · intro r nr
      rw [h14.other r (fun e => nr (by rw [e]; decide)),
          h13.other r (fun e => nr (by rw [e]; decide)),
          h12.other r (fun e => nr (by rw [e]; decide)),
          h11.regs r,
          h10.other r (fun e => nr (by rw [e]; decide)),
          h9.other r (fun e => nr (by rw [e]; decide)),
          h8.other r (fun e => nr (by rw [e]; decide)),
          h7.other r (fun e => nr (by rw [e]; decide)),
          h6.other r (fun e => nr (by rw [e]; decide)),
          h5.regs r,
          h4.other r (fun e => nr (by rw [e]; decide)),
          h3.other r (fun e => nr (by rw [e]; decide)),
          h2.other r (fun e => nr (by rw [e]; decide)),
          h1.other r (fun e => nr (by rw [e]; decide))]
    · rw [h14.other 13 (by decide),h13.other 13 (by decide),h12.other 13 (by decide),h11.regs 13,h10.other 13 (by decide),h9.other 13 (by decide),h8.other 13 (by decide),h7.other 13 (by decide),selected]
    · rw [h14.val,h13.other 13 (by decide),h12.other 13 (by decide),h11.regs 13,h10.other 13 (by decide),h9.other 13 (by decide),h8.other 13 (by decide),h7.other 13 (by decide),selected]
    · change reg (stage r (k+14)) 6 = _
      rw [h14.other 6 (by decide),h13.other 6 (by decide),alias]
    · change reg (stage r (k+14)) 7 = _
      rw [h14.other 7 (by decide),h13.val,h12.other 15 (by decide),h11.regs 15,h10.other 15 (by decide),h9.other 15 (by decide),h8.other 15 (by decide),h7.other 15 (by decide),h6.other 15 (by decide),h5.regs 15,h4.other 15 (by decide),h3.other 15 (by decide),h2.other 15 (by decide),h1.other 15 (by decide),buffer]
  · change reg (stage r k) 15 = buf at bx
    change reg (stage r k) 14 = hub at buffer
    have h1 := offsetTo o (p := 0x205c3d) h b205c3d
    have h2 := op5af4 o (p := 0x205c40) h1.dest b205c40
    have h3 := op5b23 o (p := 0x205c45) h2.dest b205c45
    have h4 := op5b29 o (p := 0x205c4b) h3.dest b205c4b
    have avail : reg (stage r (k+4)) 13 = num (4096-buf.toNat%4096) := by
      rw [h4.val,h3.val,h3.other 0 (by decide),h2.val,lo,h1.val,trim32,lo,bx,offsetBits]
      exact pageRemainder buf
    obtain ⟨h5,f5⟩ := compareCount o (p := 0x205c4e) h4.dest b205c4e
    have h6 := chooseCount o (p := 0x205c51) h5.dest b205c51
    have selected : reg (stage r (k+6)) 13 = num (chunk buf n) := by
      rw [h6.val,cc,f5,condHolds_3,Refine.cmpSpec_CF,h5.regs,h5.regs,avail,
        h4.other 3 (by decide),h3.other 3 (by decide),h2.other 3 (by decide),h1.other 3 (by decide),left]
      exact minimum buf n cap
    have h7 := op5b33 o (p := 0x205c55) h6.dest b205c55
    obtain ⟨h8,f8⟩ := op5b36 o (p := 0x205c58) h7.dest b205c58
    obtain ⟨h9,f9⟩ := directBase o (p := 0x205c5c) h8.dest b205c5c
    obtain ⟨h10,f10⟩ := toAlias o (p := 0x205c66) h9.dest b205c66
    obtain ⟨h11,f11⟩ := testAnswer o (p := 0x205c6a) h10.dest b205c6a
    have h12 := op5d6c o (p := 0x205c6d) h11.dest b205c6d
    have alias : reg (stage r (k+12)) 7 = virtualAt pa := by
      rw [h12.val,f11,h10.other 0 (by decide),h9.other 0 (by decide),h8.val,h7.val,
        h11.regs 7,h10.val,h9.val,BitVec.shiftLeft_zero,show ∀ w : Word, w + 0 = w from fun w => BitVec.add_zero w,
        h11.regs 12,h10.other 12 (by decide),h9.other 12 (by decide),h8.other 12 (by decide),h7.other 12 (by decide),h6.other 12 (by decide),h5.regs 12,h4.other 12 (by decide),h3.other 12 (by decide),h2.other 12 (by decide),h1.other 12 (by decide),phys]
      simpa only [decide_eq_true_eq] using aliasAddress pa
    have h13 := fromAddress o (p := 0x205c71) h12.dest b205c71
    have h14 := op5b53 o (p := 0x205c74) h13.dest b205c74
    refine ⟨⟨((((h1.still.trans h2.still).trans (h3.still.trans h4.still)).trans ((h5.still.trans h6.still).trans h7.still)).trans (((h8.still.trans h9.still).trans (h10.still.trans h11.still)).trans ((h12.still.trans h13.still).trans h14.still))),h14.dest,?_⟩,?_,?_,?_,?_⟩
    · intro r nr
      rw [h14.other r (fun e => nr (by rw [e]; decide)),
          h13.other r (fun e => nr (by rw [e]; decide)),
          h12.other r (fun e => nr (by rw [e]; decide)),
          h11.regs r,
          h10.other r (fun e => nr (by rw [e]; decide)),
          h9.other r (fun e => nr (by rw [e]; decide)),
          h8.other r (fun e => nr (by rw [e]; decide)),
          h7.other r (fun e => nr (by rw [e]; decide)),
          h6.other r (fun e => nr (by rw [e]; decide)),
          h5.regs r,
          h4.other r (fun e => nr (by rw [e]; decide)),
          h3.other r (fun e => nr (by rw [e]; decide)),
          h2.other r (fun e => nr (by rw [e]; decide)),
          h1.other r (fun e => nr (by rw [e]; decide))]
    · rw [h14.other 13 (by decide),h13.other 13 (by decide),h12.other 13 (by decide),h11.regs 13,h10.other 13 (by decide),h9.other 13 (by decide),h8.other 13 (by decide),h7.other 13 (by decide),selected]
    · rw [h14.val,h13.other 13 (by decide),h12.other 13 (by decide),h11.regs 13,h10.other 13 (by decide),h9.other 13 (by decide),h8.other 13 (by decide),h7.other 13 (by decide),selected]
    · change reg (stage r (k+14)) 7 = _
      rw [h14.other 7 (by decide),h13.other 7 (by decide),alias]
    · change reg (stage r (k+14)) 6 = _
      rw [h14.other 6 (by decide),h13.val,h12.other 14 (by decide),h11.regs 14,h10.other 14 (by decide),h9.other 14 (by decide),h8.other 14 (by decide),h7.other 14 (by decide),h6.other 14 (by decide),h5.regs 14,h4.other 14 (by decide),h3.other 14 (by decide),h2.other 14 (by decide),h1.other 14 (by decide),buffer]

end Transfer
end JobChannel.HTTPS.Agent.Low
