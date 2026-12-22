import Harness.Proofs.PipeStackRestore
import Harness.Proofs.CopySite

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

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}

variable {sp ret val : Word} {vs : List Word}

def Words (m : Ram) (sp : Word) : List Word → Prop
  | [] => True
  | x :: xs => Contains m sp x ∧ Words m (sp+8) xs

theorem Words.first (h : Words mem sp (val::vs)) : Contains mem sp val := h.1

theorem Words.rest (h : Words mem sp (val::vs)) : Words mem (sp+8) vs := h.2

theorem stepUp (h : Cell mem sp) : (sp + 8).toNat = sp.toNat + 8 := by
  have top := h.hi
  rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]

theorem Words.above (h : Words mem sp vs) (keep : Above mem' mem sp) :
    Words mem' sp vs := by
  induction vs generalizing sp with
  | nil => exact True.intro
  | cons z rest ih =>
    refine ⟨h.first.above (Nat.le_refl _) keep,ih h.rest ?_⟩
    intro x lo hi
    rw [stepUp h.first.toCell] at lo
    exact keep x (by omega) hi

theorem Words.shift (h : Words mem sp (val::vs)) (keep : Below mem' mem) :
    Words mem' (sp+8) vs := h.rest.above (.plain keep)

theorem Words.survive (h : Words (r.state k).cpu.external (reg (stage r k) 4) vs)
    (hold : Kept r k l) : Words (r.state l).cpu.external (reg (stage r l) 4) vs := by
  rw [hold.ptr]
  exact h.above hold.above

theorem Pushed.words (h : Pushed r k root q (reg (stage r k) 4 - 8) w)
    (prior : Words (r.state k).cpu.external (reg (stage r k) 4) vs) :
    Words (r.state (k+1)).cpu.external (reg (stage r (k+1)) 4) (w::vs) := by
  rw [h.ptr]
  unfold Words
  rw [BitVec.sub_add_cancel]
  have short : Still r k k :=
    ⟨Nat.le_refl _,fun _ lo hi => by omega,fun _ lo hi => by omega,.refl⟩
  exact ⟨⟨h.keep h.entry,h.top⟩,prior.above (spillAway h short)⟩

theorem push (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 - 8 = a) (v : Cell (r.state k).cpu.external a)
    (op : UInt8) (ok : PushOpcode op) (slice : Slice p [op]) :
    Pushed r k root (p+1) a (reg (stage r k) (gprNumber 0 0 (opcodeReg op))) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact pushStep o h pos v slice _ _ (push_r64_effect_step_data p op ok)
    (push_r64_effect_exact_data p op ok)

theorem pushHi (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 - 8 = a) (v : Cell (r.state k).cpu.external a)
    (op : UInt8) (ok : PushOpcode op) (slice : Slice p [0x41,op]) :
    Pushed r k root (p+2) a (reg (stage r k) (gprNumber 0 1 (opcodeReg op))) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact pushStep o h pos v slice _ _ (push_r64_rex_effect_step_data p 0x41 op (by decide) ok)
    (push_r64_rex_effect_exact_data p 0x41 op (by decide) ok)

end JobChannel.HTTPS.Agent.Low
